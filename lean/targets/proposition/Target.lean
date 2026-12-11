import Mathlib

open Polynomial
open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (Γ : Type) [Group Γ] [Finite Γ],
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      let p : ℚ[X] := by
        classical
        let dominatingSets := Finset.univ.powerset.filter fun S : Finset (Fin n) =>
          ∀ v : Fin n, v ∈ S ∨ ∃ w ∈ S, G.Adj v w
        exact ∑ S ∈ dominatingSets, (X : ℚ[X]) ^ S.card
      Nonempty (p.Gal ≃* Γ)
