module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalParameters
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fiber cardinality
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set OAI.NumberTheory.Transcendence PeriodBounds

namespace Root
variable {ι : Type} [Fintype ι] (r : Root ι) {t : r.σ → ℂ}

theorem degree_pos : 0 < r.e.degree := Finset.prod_pos fun i _ => (r.fresh i).2

theorem fiber_card (ht : r.e.Good t) :
    Nat.card (r.base ∩ r.param ⁻¹' {t} : Set (ι → ℂ)) = r.e.degree := by
  have eq : r.base ∩ r.param ⁻¹' {t} =
      {x | ∀ i, x i ∈ (r.e.poly i t).rootSet ℂ} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred,
      Polynomial.mem_rootSet_of_ne (ht.poly_ne _), Polynomial.coe_aeval_eq_eval,
      ReturnBounds.Equations.eval_poly]
    constructor
    · rintro ⟨hx,rfl⟩
      exact (r.solves hx).value
    · intro h
      have sol : r.e.Solves t x := ⟨ht, h⟩
      refine ⟨?_, sol.coord⟩
      change r.e.Solves _ _
      rwa [sol.coord]
  rw [eq]
  have e : {x : ι → ℂ // ∀ i, x i ∈ (r.e.poly i t).rootSet ℂ} ≃
      ((i : ι) → (r.e.poly i t).rootSet ℂ) := Equiv.subtypePiEquivPi
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree (ht.separable _) (IsAlgClosed.splits _),
    ht.natDegree]

theorem fiber_finite (t : r.σ → ℂ) :
    (r.base ∩ r.param ⁻¹' {t}).Finite := by
  rcases eq_empty_or_nonempty (r.base ∩ r.param ⁻¹' {t}) with e | ⟨x,hx,hxt⟩
  · rw [e]; exact finite_empty
  · obtain rfl : r.param x = t := hxt
    exact (Nat.card_pos_iff.mp (r.degree_pos.trans_eq
      (r.fiber_card (r.solves hx).good).symm)).2

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
