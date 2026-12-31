module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Round skies

An open condition used to keep quantitative control of angular tolerances
in a cavity (Nb). We compare three descriptions of directions:

* sky of an orthonormal frame with specified time axis;
* direction of coordinate spatial velocity;
* direction of the spatial metric-dual (in spacetime first, then restrict
  to the slice); i.e. opposite spatial momentum in the `Bichar` convention.

The latter two should be uniformly close to the first.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix

/-- Frame with good angle comparison on the null sky. -/
structure RoundFrame (g : Mat 4 4) (T : V 4) (δ : ℝ) (E : Mat 4 4) : Prop where
  sliced : Sliced g
  vertical : g 0 0 < 0
  target : (Cone.ofSlice g).time T
  ortho : pull g E = eta 4
  axis : ∃ r : ℝ, 0 < r ∧ E.col 0 = r • T
  det_pos : 0 < E.det
  spatial (v : V 3) (hv : rad v = 1) :
    rad (dir (sp (E *ᵥ tx 1 v)) - v) < δ
  dual (v : V 3) (hv : rad v = 1) :
    rad (dir (sp (g *ᵥ (E *ᵥ tx 1 v))) - v) < δ

/-- Roundness to tolerance δ using frames about time axis T. -/
def IsRound (g : Mat 4 4) (T : V 4) (δ : ℝ) : Prop :=
  ∃ E, RoundFrame g T δ E

variable {g : Mat 4 4} {T : V 4} {δ : ℝ}

theorem IsRound.sliced (h : IsRound g T δ) : Sliced g :=
  h.elim fun _ hf => hf.sliced

theorem IsRound.vertical (h : IsRound g T δ) : g 0 0 < 0 :=
  h.elim fun _ hf => hf.vertical

theorem IsRound.target (h : IsRound g T δ) : (Cone.ofSlice g).time T :=
  h.elim fun _ hf => hf.target

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
