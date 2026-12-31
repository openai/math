module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Basic

/-!
# Identifying the change of round marking

The only background conditions needed for the kinematic result are
symmetry of the metric and vanishing scale on the face.
The second marking can be on part of the cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

structure OnFace (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) : Prop where
  symm : ∀ x ∈ scri \ {0}, (g x).IsSymm
  diff : ∀ x ∈ scri \ {0}, DifferentiableAt ℝ Ω x
  zero : ∀ x ∈ scri \ {0}, Ω x = 0

structure WeakAt (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (p : V 4) : Prop where
  mem : z p ∈ scri \ {0}
  cd : ContDiffAt ℝ ∞ z p
  positive : 0 < w p
  cut : ∀ i j, w p ^ 2 * bil (g (z p)) (da i z p) (da j z p) = q p i j
  gradient : ∀ x, fderiv ℝ Ω (z p) x = w p * bil (g (z p)) (pd 0 z p) x

class SwitchAPI : Prop where
  switch {g Ω z w v z' w'} {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty)
      (hf : OnFace g Ω) (hz : Parametrizes z) (hr : Round g Ω z w v)
      (hm : ∀ p ∈ cyl, p 0 ∈ s → WeakAt g Ω z' w' p) :
    ∃ l : Label, l.Conformal ∧ ∀ p ∈ cyl, p 0 ∈ s →
      z' p = z (l.map p) ∧ w' p = l.a (sp p) * w (l.map p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
