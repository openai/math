module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Visit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Reef.Storybook

/-!
# Through-focus players

Interior WKB strategies for a single diamond, communicating with the
exterior by histories at the edge. See the protocol in Games.Session,
and Polar.Local.Storybook for the interior history invariant.

Specify a lamp giving the incident seed (with gain parameters) and a
patch geometry. For linear expansions also specify the type of linear
response (control or pin) and force. At pinned steps we use the
visit rule of Payload.Visit for emissions. The special test, if
requested, requires zero force.

In PRS, compare III.E (local recursion, including through-focus
columns and paired phase shift).

Both constructions are deterministic by ordinary functions under
hypotheses in the ultrapower, to enable iteration across many diamonds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Shop Stab.Laser.Polar.Reef Games
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- The interface to the interior invariant for nonlinear expansions.
In addition to the stage steps we'll provide slate laws, giving for
example a way to preserve the invariant when interpolating over gains. -/
def slate (h : Harbor) (l : Hy Lamp) : Slate State where
  Good T n s d x := h.pier.Run T .nonlinear n s (l.flame h.q d) 0 0 x
  Shift := h.pier.Shift

/-- Interface for linear expansions. -/
def trial (h : Harbor) (l : Hy Lamp) (d : Hy Gain) (k : Kind) (f : Hy MeanFn) :
    Trial State State where
  Good T n s bg x := h.pier.Run T k n s (l.flame h.q d) f bg x

def receipt (h : Harbor) (l : Hy Lamp) (d : Hy Gain) : Receipt :=
  Payload.receipt h l.δ l.width (Flint.device l.width) (l.strength d)

lemma Lamp.dawn_eq (l : Lamp) (q : Inlet) (d : Gain) :
    q.c.dawn (l.flame q d) = l.castLight q d := rfl

class API : Prop where
  build : ∃ i : ℝ → Inlet → Lamp → IBuilder State,
    ∀ (h : Harbor) (l : Hy Lamp), h.Core → h.FluxOK → Ready h l →
      IBuilds h (view h.q) (slate h l) (fun d => l.seed h.q d) (i h.ω.K h.q l)
  respond : ∃ i : ℝ → Inlet → Lamp → Gain → Kind → MeanFn → IResponder State,
    ∀ (h : Harbor) (l : Hy Lamp) (d : Hy Gain) (k : Kind) (f : Hy MeanFn) (special : Prop),
      h.Core → h.FluxOK → Ready h l →
      Limited d → (k = .control ∨ k = .pin) →
      TameOn h.ω.sub (h.q.c.diamond (15 * h.L)) f → (special → Ev (f = 0)) →
      IResponds h (view h.q) (slate h l) d (trial h l d k f) k f (l.seed h.q d)
        special (receipt h l d) (i h.ω.K h.q l d k f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
