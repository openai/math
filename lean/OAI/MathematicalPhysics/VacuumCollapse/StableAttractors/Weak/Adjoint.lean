module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Weak formal transpose of a first-order operator
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open MeasureTheory

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

/-- Negative transpose of `b · ∇` acting on test φ. -/
def adjFirst (b : ι → E → ℝ) (φ : E → ℝ) (x : E) :=
  (∑ i, StableAttractors.pd i (b i) x) * φ x + ∑ i, b i x * StableAttractors.pd i φ x

/-- With smooth coefficients, `b · ∇` on weak fields tests against
`-adjFirst b`. The expanded formula is exactly the divergence
product rule on test functions; it works even off U since all
terms vanish there. -/
lemma Valid.adjoint_first {U : Set E} {u : 𝒲 (E → ℝ)} (h : Valid U u)
    {b : ι → E → ℝ} (hb : ∀ i, COn ⊤ (b i) U) {φ : E → ℝ} (ht : Test U φ) :
    Valid U (fun x => ∑ i, b i x * StableAttractors.pd i u x) ∧ Test U (adjFirst b φ) ∧
    pair (fun x => ∑ i, b i x * StableAttractors.pd i u x) φ = -pair u (adjFirst b φ) := /-impl-/ by
  have ht' i := ht.mul_left (hb i)
  rw [show adjFirst b φ = ∑ i, StableAttractors.pd i (fun x => b i x * φ x) by
    funext x
    rw [adjFirst, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ U
    · exact (pd_mul i ((hb i x hx).diff le_top)
        (ht.smooth.differentiable (by simp) _)).symm
    · have z {f : E → ℝ} (hf : Test U f) : f x = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (@hf.supp x) hx)
      rw [z ((ht' i).pd i), z ht, z (ht.pd i), mul_zero, mul_zero, add_zero]]
  rw [← sum_fn₂]
  refine Finset.sum_hom_rel (r := fun v a => Valid U v ∧ Test U a ∧ pair v φ = -pair u a)
    ⟨.zero, .zero, by rw [h.pair_linear.zero, neg_zero]; exact pair_zero _⟩ ?_
  rintro i _ _ ⟨v, t, e⟩
  have p := (h.pd i).smul (hb i)
  refine ⟨p.add v, ((ht' i).pd i).add t, ?_⟩
  refine (p.pair_add v ht).trans ?_
  rw [h.pair_linear.add ((ht' i).pd i) t, e,
    (h.pd i).pair_smul (hb i) ht, h.pair_pd i (ht' i), neg_add]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
