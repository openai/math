module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Temporal size and low derivative size

For gauge bounds from uniform estimates. E.g. apply `dom_of_regular`,
then `Ray.dom_of_size` (`Geo.Ray.Symbol`) for the individual costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {n : ℕ}

theorem temporalSize_nonneg (g : Mat (n+1)) : 0 ≤ temporalSize g := by
  unfold temporalSize Mat.lapse
  positivity

theorem Gauge.Dom.of_temporalSize_le {P : Gauge} {g : ℋ (Mat (n+1))} {C : ℝ}
    (h : Ev (temporalSize g ≤ C)) : P.Dom (temporalSize g) 1 :=
  of_const (C := C) (by
    evt [h]
    rwa [Real.norm_of_nonneg (temporalSize_nonneg _), abs_one, mul_one])

namespace Ray

protected theorem size_nonneg (G : X (n+1) → Mat (n+1)) (x) : 0 ≤ size G x :=
  add_nonneg (add_nonneg (temporalSize_nonneg _) (norm_nonneg (fderiv ℝ G x)))
    (norm_nonneg (fderiv ℝ (fderiv ℝ G) x))

theorem dom_of_regular {P : Gauge} {G : ℋ (X (n+1) → Mat (n+1))}
    (h : ∃ C : ℝ, Ev (Regular G C)) (x : ℋ (X (n+1))) :
    Ev (TemporalAt 2 G x) ∧ P.Dom (size G x) 1 := by
  obtain ⟨C, h⟩ := h
  refine ⟨h.mono fun h => (h x).1, .of_const (C := C) ?_⟩
  evt [h]
  rw [Real.norm_of_nonneg (Ray.size_nonneg ..), abs_one, mul_one]
  exact (h x).2

theorem lip_of_regular {P : Gauge} {G : ℋ (X (n+1) → Mat (n+1))}
    (h : ∃ C : ℝ, Ev (Regular G C)) (x y : ℋ (X (n+1))) :
    P.Dom (G x - G y) ‖x-y‖ := by
  obtain ⟨C, h⟩ := h
  refine .of_const (C := C) ?_
  evt [h]
  rw [abs_norm]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (h z).1.smooth.differentiableAt (by simp)) ?_ trivial trivial
  intro z _
  refine le_trans ?_ (h z).2
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (temporalSize_nonneg _)) (norm_nonneg (fderiv ℝ (fderiv ℝ G) z))

end Ray

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
