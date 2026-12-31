module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz

/-!
# Second partials of a product
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {E F G H ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E}

theorem pd_pd_bilinear (B : F →L[ℝ] G →L[ℝ] H) (i j : ι) {f : E → F} {g : E → G}
    (hf : CAt 2 f x) (hg : CAt 2 g x) :
    pd i (pd j (fun y => B (f y) (g y))) x =
      B (pd i (pd j f) x) (g x) + B (pd j f x) (pd i g x) +
        B (pd i f x) (pd j g x) + B (f x) (pd i (pd j g) x) := by
  have s : splits [i, j] = [([i, j], []), ([j], [i]), ([i], [j]), ([], [i, j])] := by
    rw [show [i, j] = ([] ++ [i]) ++ [j] from rfl, splits_snoc, splits_snoc, splits_nil]
    rfl
  simpa only [s, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pds_cons, pds_nil, add_assoc] using pds_bilinear B [i, j] hf hg

theorem pd_pd_smul {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (i j : ι) {f : E → A} {g : E → F} (hf : CAt 2 f x) (hg : CAt 2 g x) :
    pd i (pd j (fun y => f y • g y)) x =
      pd i (pd j f) x • g x + pd j f x • pd i g x +
        pd i f x • pd j g x + f x • pd i (pd j g) x :=
  pd_pd_bilinear (.lsmul ℝ A) i j hf hg

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
