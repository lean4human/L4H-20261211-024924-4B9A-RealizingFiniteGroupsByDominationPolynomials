import Target
import Obstruction

open Classical Polynomial in
theorem DomTrace.identify (n : ℕ) (G : SimpleGraph (Fin n)) :
    DomTrace.poly ℚ G =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) =>
        ∀ v : Fin n, v ∈ S ∨ ∃ w ∈ S, G.Adj v w), (X : ℚ[X]) ^ S.card := by
  unfold DomTrace.poly
  apply Finset.sum_congr
  · ext S
    simp only [DomTrace.mem_sets, DomTrace.hit, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
  · intro S _
    rfl

theorem DomTrace.order {A : Type} [Group A]
    (e : A ≃* Multiplicative (ZMod 3)) : Nat.card A = 3 := by
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (ZMod 3) = 3
  simp [Nat.card_eq_fintype_card]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro universal
  obtain ⟨n,G,⟨e⟩⟩ := universal (Multiplicative (ZMod 3))
  have ban := DomTrace.impossible G
  rw [DomTrace.identify n G] at ban
  exact ban (DomTrace.order e)
