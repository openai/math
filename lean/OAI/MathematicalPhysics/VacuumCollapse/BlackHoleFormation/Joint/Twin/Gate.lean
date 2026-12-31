module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Tie

/-!
# Selecting a twin attachment

The color argument:

* Consider signals with arbitrarily long prehistory in E.
* Minimize seam gap. Tune a continuous chamber family to arrange a tie,
  with minimizers in two corridors up to an intermediate epoch.
* Any succeeding cap construction respecting seam transport inherits
  the tie at the gate.
* The gate sets reached via each corridor give a bicoloring: indeed
  in case of overlap there could be no one-sided support, by opening
  one of two incoming angles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin

set_option autoImplicit false
noncomputable section

public section
open SmoothBranching
open Filter Set SmoothBranching.World SmoothBranching.Middle SmoothBranching.Attach.Beacon Paint
open scoped Topology Matrix.Norms.Elementwise

/-- The twin chamber family. The sign of the last spatial component
at an intermediate epoch classifies signals into two separated windows.
Continuity in the dial is required **only** of chamber geometry, not of
any horizon, distinguished ray, or the eventual deck construction. -/
structure Dial (g : unitInterval → Met) (T : ℝ) (H : V 3 → ℝ) (a t : ℝ) : Prop where
  lights : ∀ d, ∃ P y, Shines (g d) T H a P y
  early : ∀ d, EqOn (g d) (g 0) eCoords
  cont : ∀ d, TendsCOn 0 (𝓝 d) g (g d) room
  aperture : a ∈ Ioo 0 0.0001
  range : ∀ x, rad x = 1 → H x ∈ Ioo 0.136 0.183
  height : ∀ x, x ≠ 0 → ContinuousAt (H ∘ angle) x
  time : t ∈ Ioo 0 T
  split : ∀ d x y z, x 0 = 0 → y 0 = t → z 0 = T →
    (Lor.ofSlice (g d)).Causal room x y → (Lor.ofSlice (g d)).Causal room y z →
    (0.01 < sp y 2 ∧ d ≠ 1) ∨ (sp y 2 < -0.01 ∧ d ≠ 0)

/-- Any reference deck respecting seam transport has a tied coloring.
Here we allow `g'` in the conclusion for convenience: `gate` uses the
E metric only on `eCoords`. -/
@[expose] def Colored (g : Met) (T : ℝ) (H : V 3 → ℝ) (a : ℝ) : Prop :=
  ∀ (B : Middle.Base) (k : ℕ) (μ : ℝ) (g' : Met), 10 ≤ k →
    B.Ok 1 k → B.StaticTail μ → EqOn g g' eCoords → Route g T H a B →
    ∃ C, Bicolor B.last (gate g' B B.gm) C

class PairAPI : Prop where
  dial {g T H a t} (h : Dial g T H a t) : ∃ d, Colored (g d) T H a

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin
