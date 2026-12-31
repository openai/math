module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Zoom

/-!
# A far-end estimate up to (early) future null infinity
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- A weighted conormal jet norm after pulling back by `zoom`.
Point `z` is in the original chart. -/
def skyErr (k : ℕ) (s c : ℝ) (g : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  bnorm2 k 0.5 (Coord.pullback (zoom c) g - sky s) (zoom c⁻¹ z)

/-- A far-end region in the future chart, used for `D` large and `T` close to 0.
The parameter `q=D−t` is large, comparable to the zoom factor. -/
def skyZone (D T : ℝ) : Set (V 4) :=
  {z | z 0 < T ∧ 0 < x z ∧ (D - z 0) * x z < 1.2}

structure SkyClose (k : ℕ) (D T : ℝ) (g : V 4 → Mat 4 4) : Prop where
  vacuum : VacuumOn (k + 2) (skyZone D T) g
  estimate (z) : z ∈ skyZone D T → ∀ c : ℝ, D - z 0 ∈ Ioo (0.99 * c) (1.01 * c) →
    skyErr k 1 c g z ≤ c ^ (-0.125 : ℝ)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
