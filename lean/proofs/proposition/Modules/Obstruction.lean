import Mathlib
import Target

section
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V]

def hit (G : SimpleGraph V) (S : Finset V) :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

open Classical in
noncomputable def sets (G : SimpleGraph V) :=
  (univ : Finset V).powerset.filter (hit G)

@[simp] lemma mem_sets {G : SimpleGraph V} {S : Finset V} : S ∈ sets G ↔ hit G S := by
  classical
  simp [sets]

noncomputable def poly (R : Type) [CommRing R] (G : SimpleGraph V) : R[X] :=
  ∑ S ∈ sets G, X^S.card

lemma poly_map {R T : Type} [CommRing R] [CommRing T] (G : SimpleGraph V) (f : R →+* T) :
    (poly R G).map f = poly T G := by simp [poly,Polynomial.map_sum]

lemma poly_coeff (R : Type) [CommRing R] (G : SimpleGraph V) (i : ℕ) :
    (poly R G).coeff i = ((sets G).filter (fun S => S.card = i)).card := by
  simp [poly,finsetSum_coeff,coeff_X_pow,eq_comm]

lemma top_set (G : SimpleGraph V) : univ ∈ sets G := by
  exact mem_sets.mpr fun v => Or.inl (mem_univ v)

lemma deg (R : Type) [CommRing R] [Nontrivial R] (G : SimpleGraph V) :
    (poly R G).natDegree = Fintype.card V ∧ (poly R G).Monic := by
  have h : (poly R G).coeff (Fintype.card V) = 1 := by
    rw [poly_coeff]
    have e : ((sets G).filter fun S => S.card = Fintype.card V) = {univ} := by
      ext S
      rw [mem_filter,mem_singleton,card_eq_iff_eq_univ]
      exact and_iff_right_of_imp fun e => e.symm ▸ top_set G
    simp [e]
  have ub : (poly R G).natDegree ≤ Fintype.card V := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    rw [natDegree_X_pow]
    exact card_le_univ _
  have eq := le_antisymm ub (le_natDegree_of_ne_zero (h ▸ one_ne_zero))
  exact ⟨eq,by rw [Monic,leadingCoeff,eq,h]⟩

lemma no_positive (G : SimpleGraph V) (x : ℝ) (hx : 0 < x) :
    0 < (poly ℝ G).eval x := by
  simp only [poly,eval_finsetSum,eval_pow,eval_X]
  exact sum_pos (fun _ _ => pow_pos hx _) ⟨_,top_set G⟩
end DomTrace
end

section
open Finset
namespace DomTrace
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
open Classical in
noncomputable def live : Finset V := univ.filter (fun v => ∃ u, G.Adj v u)
open Classical in
noncomputable def bad : Finset (Finset V) :=
  ((live G).powersetCard 2).filter fun T => ¬hit G Tᶜ

lemma witness {T : Finset V} (h : T ∈ bad G) :
    ∃ x y : V, T = {x,y} ∧ G.Adj x y ∧ ∀ z, G.Adj x z → z = y := by
  classical
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨u,t⟩ := mem_powersetCard.mp m
  unfold hit at e
  push Not at e
  obtain ⟨x,hx,f⟩ := e
  have a : x ∈ T := by simpa using hx
  obtain ⟨y,hy⟩ := (mem_filter.mp (u a)).2
  have ymem (z : V) (hz : G.Adj x z) : z ∈ T := by
    by_contra j
    exact f z (mem_compl.mpr j) hz
  have eq : T = {x,y} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr (ymem y hy))) ?_
    simp [t,hy.ne]
  refine ⟨x,y,eq,hy,fun z hz => ?_⟩
  have hz' := ymem z hz
  rw [eq,mem_insert,mem_singleton] at hz'
  exact hz'.resolve_left hz.ne.symm

theorem remove : ∃ S ∈ sets G, S.card + (bad G).card = Fintype.card V := by
  classical
  choose x y ht ha hu using fun T : (bad G) => witness G T.property
  have inj : Function.Injective x := by
    intro T U e
    have f := ha U
    rw [← e] at f
    apply Subtype.ext
    rw [ht T,ht U,← e,hu T _ f]
  let R := univ.image x
  refine ⟨Rᶜ,mem_sets.mpr ?_,?_⟩
  · intro v
    by_cases h : v ∈ R
    · obtain ⟨T,_,rfl⟩ := mem_image.mp h
      right
      refine ⟨y T,mem_compl.mpr ?_,ha T⟩
      intro b
      obtain ⟨U,_,e⟩ := mem_image.mp b
      have k := (ha T).symm
      rw [← e] at k
      have eq : U = T := by
        apply Subtype.ext
        rw [ht U,ht T,← e,← hu U _ k,pair_comm]
      subst U
      exact (ha T).ne e
    exact Or.inl (mem_compl.mpr h)
  · have c : R.card = (bad G).card := by simp [R,card_image_of_injective _ inj]
    rw [← c,card_compl]
    have := card_le_univ R
    omega
end DomTrace
end

section
open Polynomial
namespace DomTrace

noncomputable def moment (p : ℝ[X]) : ℝ :=
  (p.coeff 1)^2 - 2*p.coeff 2 - p.coeff 1

lemma coeff_one_mul (p q : ℝ[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide]
  simp

lemma coeff_two_mul (p q : ℝ[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 + p.coeff 2*q.coeff 0 := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide]
  simp [add_assoc]

lemma add_moment (p q : ℝ[X]) (hp : p.coeff 0 = 1) (hq : q.coeff 0 = 1) :
    moment (p*q) = moment p + moment q := by
  unfold moment
  rw [coeff_one_mul,coeff_two_mul,hp,hq]
  ring

lemma flip (x : ℝ) : (X - C x).reverse = 1 - C x * X := by
  ext n
  rw [coeff_reverse,natDegree_X_sub_C]
  cases n with
  | zero => rw [revAt_le (by omega)]; simp [coeff_one]
  | succ n =>
    cases n with
    | zero => rw [revAt_le (by omega)]; simp [coeff_one]
    | succ n => rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_X,coeff_one]

lemma add_root (p : ℝ[X]) (hp : p.Monic) (x : ℝ) :
    moment ((X-C x)*p).reverse = x^2+x+moment p.reverse := by
  have h : p.reverse.coeff 0 = 1 := by
    rw [coeff_reverse,revAt_le (by omega),Nat.sub_zero]
    exact hp
  rw [reverse_mul_of_domain,flip,add_moment _ _ (by simp) h]
  congr 1
  simp [moment,coeff_one]
end DomTrace
end

section
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma live_sub (S : Finset V) (h : hit G Sᶜ) : S ⊆ live G := by
  classical
  intro v hv
  obtain z|⟨u,_,e⟩ := h v
  · exact (mem_compl.mp z hv).elim
  exact mem_filter.mpr ⟨mem_univ _,u,e⟩

open Classical in
noncomputable def good (k : ℕ) :=
  ((live G).powersetCard k).filter fun T => hit G Tᶜ

lemma reverse_coeff (k : ℕ) : (poly ℝ G).reverse.coeff k = (good G k).card := by
  classical
  rw [coeff_reverse,(deg ℝ G).1,poly_coeff]
  congr 1
  refine card_bij' (fun s _ => sᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨e,h⟩ := mem_filter.mp hs
    have y : hit G sᶜᶜ := by simpa using (mem_sets.mp e)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨live_sub G sᶜ y,?_⟩,y⟩
    have := card_le_univ s
    rw [card_compl]
    by_cases u : k ≤ Fintype.card V
    · rw [revAt_le u] at h; omega
    rw [revAt_eq_self_of_lt (by omega)] at h
    omega
  · intro t ht
    obtain ⟨e,g⟩ := mem_filter.mp ht
    obtain ⟨_,rfl⟩ := mem_powersetCard.mp e
    exact mem_filter.mpr ⟨mem_sets.mpr g, by rw [card_compl,revAt_le (card_le_univ _)]⟩
  · intro s _;exact compl_compl _
  · intro t _;exact compl_compl _

lemma one : good G 1 = (live G).powersetCard 1 := by
  classical
  refine filter_true_of_mem ?_
  intro S h
  obtain ⟨ss,k⟩ := mem_powersetCard.mp h
  obtain ⟨x,rfl⟩ := card_eq_one.mp k
  obtain ⟨y,hy⟩ := (mem_filter.mp (ss (mem_singleton_self x))).2
  intro v
  by_cases e : v=x
  · subst v
    exact Or.inr ⟨y,mem_compl.mpr (by simpa using hy.ne.symm),hy⟩
  exact Or.inl (by simpa using e)

theorem graph_moment : moment (poly ℝ G).reverse = 2*(bad G).card := by
  classical
  unfold moment
  rw [reverse_coeff,reverse_coeff,one,card_powersetCard,Nat.choose_one_right]
  have h : (good G 2).card + (bad G).card = (live G).card.choose 2 := by
    unfold good bad
    rw [card_filter_add_card_filter_not,card_powersetCard]
  have z : 2*((good G 2).card + (bad G).card)+(live G).card = (live G).card^2 := by
    rw [h,Nat.choose_two_right]
    have k : 2 ∣ (live G).card * ((live G).card-1) := by
      rcases Nat.even_or_odd (live G).card with e|e
      · exact dvd_mul_of_dvd_left e.two_dvd _
      obtain ⟨v,q⟩ := e
      rw [q,Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.mul_div_cancel' k,pow_two,Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel
      (Nat.le_mul_self _)]
  have y : 2*((good G 2).card + ((bad G).card:ℝ))+(live G).card = ((live G).card:ℝ)^2 :=
    by exact_mod_cast z
  linarith
end DomTrace
end

section
open Polynomial
namespace DomTrace

noncomputable def cost (x : ℝ) : ℝ := if x = 0 then 0 else x^2+x-2

lemma sum_cost (s : Multiset ℝ) :
    (s.map cost).sum =
    moment (s.map (fun x => X-C x)).prod.reverse -
      2*((s.card:ℝ) - (s.count 0:ℝ)) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero,Multiset.prod_zero, Multiset.card_zero, Multiset.count_zero]; norm_num [moment, coeff_reverse, revAt_eq_self_of_lt, coeff_one]
  | cons x s ih =>
    have m : (s.map fun x => X-C x).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      add_root _ m,Multiset.card_cons,Multiset.count_cons]
    by_cases e : x = 0
    · subst x; simp [cost]
    simp [cost,e,Ne.symm e];ring

lemma total_cost (p : ℝ[X]) (hp : p.Monic) (hs : p.Splits) :
    (p.roots.map cost).sum =
    moment p.reverse - 2*((p.natDegree:ℝ)-(p.natTrailingDegree:ℝ)) := by
  rw [sum_cost,← hs.eq_prod_roots_of_monic hp,splits_iff_card_roots.mp hs,count_roots,
    rootMultiplicity_eq_natTrailingDegree]
  simp
end DomTrace
end

section
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)
open Classical in
noncomputable def far (S : Finset V) :=
  univ.filter fun v => ¬ (v ∈ S ∨ ∃ u ∈ S, G.Adj v u)

lemma far_sym (S T : Finset V) : T ⊆ far G S ↔ S ⊆ far G T := by
  classical
  suffices h : ∀ A B, B ⊆ far G A → A ⊆ far G B from ⟨h S T,h T S⟩
  intro A B h a ha
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro (b|⟨v,hv,e⟩)
  · exact (mem_filter.mp (h b)).2 (.inl ha)
  exact (mem_filter.mp (h hv)).2 (.inr ⟨a,ha,e.symm⟩)

lemma far_zero (S : Finset V) : far G S = ∅ ↔ hit G S := by
  classical
  simp [far,Finset.ext_iff,hit]
  grind

lemma parity : (sets G).card % 2 = 1 := by
  classical
  let F := (univ : Finset V).powerset
  let f (p : Finset V × Finset V) : ZMod 2 := if p.2 ⊆ far G p.1 then 1 else 0
  have main : ∑ p ∈ F ×ˢ F, f p = 1 := by
    let z : Finset V × Finset V := (∅,∅)
    have hz : z ∈ F ×ˢ F := by simp [F,z]
    rw [← add_sum_erase _ f hz]
    have e : f z = 1 := by simp [f,z]
    rw [e]
    apply add_eq_left.mpr
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨S,T⟩ _
      simp only [f,Prod.swap,far_sym G S T]
      split <;> decide
    · rintro ⟨S,T⟩ h hf g
      have st : T = S := congrArg Prod.fst g
      subst T
      have u : S ⊆ far G S := by
        by_contra n
        exact hf (ite_eq_right n)
      have es : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        (mem_filter.mp (u ha)).2 (.inl ha)
      exact (mem_erase.mp h).1 (by rw [es])
    · intros; rfl
    · rintro ⟨S,T⟩ h
      simp [z,F,ne_eq] at h ⊢
      tauto
  have row (S : Finset V) : ∑ T ∈ F, f (S,T) = if hit G S then 1 else 0 := by
    have e : F.filter (fun T => T ⊆ far G S) = (far G S).powerset := by
      ext; simp [F]
    simp only [f,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow]
    rw [show ((2:ℕ):ZMod 2) = 0 by decide]
    split
    · rename_i h
      rw [(far_zero G S).mpr h,card_empty,pow_zero]
    · rename_i h
      exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ((far_zero G S).not.mpr h)))
  rw [sum_product] at main
  simp_rw [row] at main
  have e : ((sets G).card : ZMod 2) = 1 := by
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sets,F] using main
  simpa [show ZMod.val (1 : ZMod 2) = 1 by decide] using congrArg ZMod.val e
end DomTrace
end

section
open Polynomial Finset
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma upper (h : (poly ℝ G).Splits) : ((poly ℝ G).roots.map cost).sum ≤ 0 := by
  classical
  obtain ⟨S,hS,k⟩ := remove G
  have u : (poly ℝ G).natTrailingDegree ≤ S.card := by
    apply natTrailingDegree_le_of_ne_zero
    rw [poly_coeff]
    exact_mod_cast (show ((sets G).filter (fun T => T.card = S.card)).card ≠ 0 from
      card_ne_zero.mpr ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩)
  rw [total_cost _ (deg ℝ G).2 h, graph_moment, (deg ℝ G).1,← k]
  push_cast
  have e : ((poly ℝ G).natTrailingDegree:ℝ) ≤ S.card := by exact_mod_cast u
  linarith

lemma not_one {K : Type} [Field K] [CharZero K] {x : K}
    (h : x ∈ (poly K G).roots) : x ≠ -1 := by
  intro e
  subst x
  have ev := (mem_roots (deg K G).2.ne_zero).mp h
  have z : (poly ℤ G).eval (-1) = 0 := by
    apply FaithfulSMul.algebraMap_injective ℤ K
    rw [map_zero,← eval_map_apply,poly_map,map_neg,map_one]
    exact ev
  have u := congrArg (algebraMap ℤ (ZMod 2)) z
  rw [← eval_map_apply,poly_map,map_neg,map_one,map_zero,show (-1:ZMod 2)=1 by decide] at u
  simp only [poly,eval_finsetSum,eval_pow,eval_X,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  have r := congrArg ZMod.val u
  simp only [ZMod.val_natCast,ZMod.val_zero,parity] at r
  contradiction
end DomTrace
end

section
open Polynomial
namespace DomTrace
variable {V K : Type} [Fintype V] [Field K] [CharZero K] (G : SimpleGraph V)
omit [CharZero K] in
lemma move (h : (poly K G).Splits) {L : Type} [Field L] (E : K →+* L) :
    (poly K G).roots.map E = (poly L G).roots := by
  rw [roots_map_of_injective_of_card_eq_natDegree E.injective (splits_iff_card_roots.mp h),poly_map]

omit [CharZero K] in
lemma integral {x : K} (h : x ∈ (poly K G).roots) : IsIntegral ℤ x := by
  refine ⟨poly ℤ G,(deg ℤ G).2,?_⟩
  rw [eval₂_eq_eval_map,poly_map]
  exact (mem_roots (deg K G).2.ne_zero).mp h

lemma permute (h : (poly K G).Splits) (σ : K ≃ₐ[ℚ] K) :
    (poly K G).roots.map σ = (poly K G).roots :=
  move G h σ.toRingEquiv.toRingHom

lemma npos (h : (poly K G).Splits) (E : K →+* ℝ) {x : K}
    (hx : x ∈ (poly K G).roots) (σ : K ≃ₐ[ℚ] K) : E (σ x) ≤ 0 := by
  have u : σ x ∈ (poly K G).roots := by
    have m := Multiset.mem_map_of_mem σ hx
    rwa [permute G h] at m
  have m := Multiset.mem_map_of_mem E u
  rw [move G h] at m
  by_contra! f
  exact (no_positive G _ f).ne' ((mem_roots (deg ℝ G).2.ne_zero).mp m)

omit [CharZero K] in
lemma moved (σ : (poly ℚ G).Gal) (h : σ ≠ 1) :
    ∃ x ∈ (poly (poly ℚ G).SplittingField G).roots, σ x ≠ x := by
  classical
  by_contra! f
  apply h
  apply Polynomial.Gal.ext
  intro x hx
  apply f
  rw [← poly_map G (algebraMap ℚ (poly ℚ G).SplittingField)]
  exact (mem_rootSet.mp hx).2 |> fun e =>
    (mem_roots ((deg ℚ G).2.map _).ne_zero).mpr (by rw [IsRoot,eval_map_algebraMap];exact e)

lemma sum_triple {A : Type} (s : Multiset A) (f g h : A → ℝ)
    (pos : ∀ x ∈ s, 0 ≤ f x + g x + h x)
    (has : ∃ x ∈ s, 0 < f x + g x + h x) :
    0 < (s.map f).sum + (s.map g).sum + (s.map h).sum := by
  have eq : (s.map (fun x => f x+g x+h x)).sum =
      (s.map f).sum + (s.map g).sum + (s.map h).sum := by
    clear pos has
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih];ring
  rw [← eq]
  obtain ⟨x,hx,hp⟩ := has
  refine hp.trans_le (Multiset.single_le_sum ?_ _ (Multiset.mem_map_of_mem _ hx))
  intro v hv
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv
  exact pos y hy
end DomTrace
end

section
namespace DomTrace

theorem strict (x y z : ℝ) (t u v : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (z1 : z ≠ 1)
    (x2 : x ≠ 2) (y2 : y ≠ 2) (z2 : z ≠ 2)
    (ht : x+y+z = t) (hu : x*y+y*z+z*x = u) (hv : x*y*z = v) :
    0 < x^2+y^2+z^2 - (x+y+z) - 6 := by
  have var : 3*(u:ℝ) < t^2 := by
    rw [← hu,← ht]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr xy),sq_nonneg (x-z),sq_nonneg (y-z)]
  have tr : 0 < (t:ℝ) := by rw [← ht]; positivity
  have sum : x^2+y^2+z^2 = (t:ℝ)^2-2*u := by rw [← ht,← hu];ring
  rw [sum,ht]
  by_cases hi : 6 ≤ (t:ℝ)
  · nlinarith
  have disc : (0:ℝ) < t^2*u^2 - 4*u^3 - 4*t^3*v - 27*v^2 + 18*t*u*v := by
    rw [← ht,← hu,← hv]
    convert sq_pos_of_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)) using 1
    ring
  have avoid : (1:ℝ)-t+u-v ≠ 0 := by
    rw [← ht,← hu,← hv]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr x1.symm)
      (sub_ne_zero.mpr y1.symm)) (sub_ne_zero.mpr z1.symm) using 1
    ring
  have a : 0 < t := by exact_mod_cast tr
  have b : t < 6 := by exact_mod_cast lt_of_not_ge hi
  have c : 0 < u := by exact_mod_cast (show 0 < (u:ℝ) by rw [← hu]; positivity)
  have d : 3*u < t^2 := by exact_mod_cast var
  have e : 0 < v := by exact_mod_cast (show 0 < (v:ℝ) by rw [← hv]; positivity)
  have f : 0 < t^2*u^2 - 4*u^3 - 4*t^3*v - 27*v^2 + 18*t*u*v := by exact_mod_cast disc
  have g : 1-t+u-v ≠ 0 := by exact_mod_cast avoid
  suffices 0 < t^2-2*u-t-6 by exact_mod_cast this
  have avoid2 : (8:ℝ)-4*t+2*u-v ≠ 0 := by
    rw [← ht,← hu,← hv]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr x2.symm)
      (sub_ne_zero.mpr y2.symm)) (sub_ne_zero.mpr z2.symm) using 1
    ring
  have g2 : 8-4*t+2*u-v ≠ 0 := by exact_mod_cast avoid2
  clear * - a b c d e f g g2
  have h : u ≤ 8 := by nlinarith
  interval_cases t <;> interval_cases u <;> norm_num at * <;> try nlinarith
  all_goals
    have cap : v ≤ 6 := by by_contra! bad; nlinarith
    interval_cases v <;> norm_num at *
end DomTrace
end

section
open Polynomial NumberField NumberField.InfinitePlace
namespace DomTrace

theorem real (p : ℚ[X]) (c : Nat.card p.Gal = 3) :
    Nonempty (p.SplittingField →+* ℝ) := by
  let K := p.SplittingField
  classical
  have : NumberField K := {}
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have f : Module.finrank ℚ K = 3 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact c
  have g := card_add_two_mul_card_eq_rank K
  rw [f] at g
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp
    (show 0 < nrRealPlaces K by omega)
  exact ⟨embedding_of_isReal hw⟩

variable {K : Type} [Field K] [CharZero K]

lemma fixed [FiniteDimensional ℚ K] [IsGalois ℚ K] (x : K) (h : IsIntegral ℤ x)
    (hx : ∀ f : K ≃ₐ[ℚ] K, f x = x) : ∃ a : ℤ, x = a := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr hx)
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h)
  exact ⟨a, by simp⟩

lemma three {G : Type} [Group G] (c : Nat.card G = 3) :
    ∃ s : G, s ≠ 1 ∧ s^3 = 1 ∧ ∀ g : G, g = 1 ∨ g = s ∨ g = s*s := by
  classical
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card G ≠ 0)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at c
  have := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card G)
  obtain ⟨s,hs⟩ := exists_ne (1:G)
  have p : s^3 = 1 := by rw [← c];exact pow_card_eq_one
  have ss : s*s ≠ 1 := by
    intro h
    rw [pow_succ,pow_two,h,one_mul] at p
    exact hs p
  have st : s ≠ s*s := by
    intro h
    exact hs (mul_left_cancel (show s*s=s*1 by rw [← h,mul_one]))
  have eq : ({1,s,s*s} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs.symm,ss.symm,st,c]
  refine ⟨s,hs,p,fun g => ?_⟩
  have h : g ∈ ({1,s,s*s} : Finset G) := by rw [eq];simp
  simpa using h
end DomTrace
end

section
open Polynomial
namespace DomTrace
variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
  (s : K ≃ₐ[ℚ] K) (E : K →+* ℝ)

noncomputable def term (x : ℝ) : ℝ := if x = 0 then 0 else x^2+x-2

lemma orbit (cyc : ∀ x, s (s (s x)) = x)
    (gen : ∀ g : K ≃ₐ[ℚ] K, g = 1 ∨ g = s ∨ g = s*s)
    (x : K) (h : IsIntegral ℤ x)
    (le : ∀ g : K ≃ₐ[ℚ] K, E (g x) ≤ 0) (ex : x ≠ -1) :
    0 ≤ term (E x) + term (E (s x)) + term (E (s (s x))) ∧
    (s x ≠ x → 0 < term (E x) + term (E (s x)) + term (E (s (s x)))) := by
  have fix (u : K) (i : IsIntegral ℤ u) (f : s u = u) : ∃ a : ℤ, E u = a := by
    obtain ⟨a,rfl⟩ := fixed u i (by
      intro g
      rcases gen g with rfl|rfl|rfl
      · rfl
      · exact f
      · exact (congrArg s f).trans f)
    exact ⟨a,by simp⟩
  have l : E x ≤ 0 := le 1
  by_cases b : s x = x
  · obtain ⟨a,ea⟩ := fix x h b
    have az : a ≤ 0 := by exact_mod_cast (ea ▸ l : (a:ℝ) ≤ 0)
    have an : a ≠ -1 := by
      rintro rfl
      exact ex (E.injective (by simpa using ea))
    rw [b,b,ea]
    refine ⟨?_,fun n => (n rfl).elim⟩
    by_cases ae : a = 0
    · simp [term,ae]
    have al : (a:ℝ) ≤ -2 := by exact_mod_cast (show a ≤ -2 by omega)
    simp only [term,Int.cast_eq_zero,ae,ite_false]
    nlinarith
  have y := h.map (s.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (s x) at y
  have z := y.map (s.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (s (s x)) at z
  obtain ⟨t,ht⟩ := fix (-(x+s x+s (s x))) ((h.add y).add z).neg (by
    simp only [map_neg,map_add,cyc]; ring)
  obtain ⟨u,hu⟩ := fix (x*s x+s x*s (s x)+s (s x)*x)
    (((h.mul y).add (y.mul z)).add (z.mul h)) (by simp only [map_add,map_mul,cyc];ring)
  obtain ⟨v,hv⟩ := fix (-(x*s x*s (s x))) ((h.mul y).mul z).neg
    (by simp only [map_neg,map_mul,cyc];ring)
  have neq (g : K ≃ₐ[ℚ] K) (r : ℚ) : E (g x) ≠ r := by
    intro e
    have w : x = algebraMap ℚ K r := g.injective (E.injective (by simpa using e))
    exact b (by rw [w];simp)
  have nz (g : K ≃ₐ[ℚ] K) : E (g x) ≠ 0 := by simpa using neq g 0
  have pos (g : K ≃ₐ[ℚ] K) : 0 < -E (g x) := neg_pos.mpr (lt_of_le_of_ne (le g) (nz g))
  have one (g : K ≃ₐ[ℚ] K) : -E (g x) ≠ 1 := by
    intro e;exact neq g (-1) (by push_cast;linarith)
  have two (g : K ≃ₐ[ℚ] K) : -E (g x) ≠ 2 := by
    intro e;exact neq g (-2) (by push_cast;linarith)
  have a : x ≠ s (s x) := fun e => b ((congrArg s e).trans (cyc x))
  have q := strict _ _ _ t u v (pos 1) (pos s) (pos (s*s))
    (neg_injective.ne (E.injective.ne (Ne.symm b))) (neg_injective.ne (E.injective.ne a))
    (neg_injective.ne (E.injective.ne (s.injective.ne (Ne.symm b))))
    (one 1) (one s) (one (s*s)) (two 1) (two s) (two (s*s))
    (by rw [← ht];simp;ring) (by rw [← hu];simp) (by rw [← hv];simp)
  have k : 0 < term (E x) + term (E (s x)) + term (E (s (s x))) := by
    have n1 : E x ≠ 0 := nz 1
    have n2 : E (s (s x)) ≠ 0 := nz (s*s)
    simp only [term,n1,nz s,n2,ite_false]
    change 0 < (-E x)^2+(-E (s x))^2+(-E (s (s x)))^2 -
      (-E x + -E (s x) + -E (s (s x))) - 6 at q
    linarith
  exact ⟨k.le,fun _ => k⟩
end DomTrace
end

section
open Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem lower {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (E : K →+* ℝ) (h : (poly K G).Splits)
    (s : K ≃ₐ[ℚ] K) (pow : s^3 = 1)
    (gen : ∀ g : K ≃ₐ[ℚ] K, g = 1 ∨ g = s ∨ g = s*s)
    (non : ∃ x ∈ (poly K G).roots, s x ≠ x) :
    0 < ((poly ℝ G).roots.map cost).sum := by
  let r := (poly K G).roots
  let f (x : K) := term (E x)
  have cyc (x : K) : s (s (s x)) = x := by
    have p : s*(s*s) = 1 := by rw [← pow_two,← pow_succ',pow]
    exact DFunLike.congr_fun p x
  have o (x : K) (hx : x ∈ r) :=
    orbit s E cyc gen x (integral G hx) (npos G h E hx) (not_one G hx)
  obtain ⟨x,hx,ne⟩ := non
  have a := sum_triple r f (f ∘ s) (f ∘ (s*s : K ≃ₐ[ℚ] K))
    (fun y hy => (o y hy).1) ⟨x,hx,(o x hx).2 ne⟩
  rw [← Multiset.map_map (g := f) (f := (⇑s)),← Multiset.map_map (g := f) (f := (⇑(s*s)))] at a
  have z (u : K ≃ₐ[ℚ] K) : r.map u = r := permute G h u
  rw [z,z] at a
  rw [← move G h E,Multiset.map_map]
  exact (show 0 < (r.map f).sum by linarith)

theorem impossible : Nat.card (poly ℚ G).Gal ≠ 3 := by
  intro c
  let p := poly ℚ G
  let K := p.SplittingField
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨E⟩ := real p c
  have sp : (poly K G).Splits := by
    rw [← poly_map G (algebraMap ℚ K)]
    exact SplittingField.splits p
  have hs : (poly ℝ G).Splits := by rw [← poly_map G E]; exact sp.map E
  obtain ⟨s,h,pow,gen⟩ := three (G := K ≃ₐ[ℚ] K) c
  exact (upper G hs).not_gt (lower G E sp s pow gen (moved G s h))

end DomTrace
end
