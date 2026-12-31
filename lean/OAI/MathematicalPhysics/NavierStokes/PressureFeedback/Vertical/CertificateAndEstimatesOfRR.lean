module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Traverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical

open Relay PressureFeedback Analysis.AsymptoticField Set SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [param : Params]
variable {w : World Index} (e : Ship) (g : Deck)

/-- Leading frames on the slot stack. -/
def panel (f : Flight w 16) (x : AsymptoticVector3) : Panel where
  F n θ := w.pathM (x, θ) (f.F n).1
  B n θ := w.pathM (x, θ) (DifferentialLayer.beta (f.F n))

/-- Through-lane geometric certificate. -/
def Round (turn : 𝓡) (f : Flight w 16) : Prop :=
  ∀ x ∈ g.lanes,
    (panel f x).Checked g.toWatch turn (e.reed.axis (x 2))
      (fun i => e.reed.slope i (x 2)) (e.focus (x 2))

/-- Probe oscillation price at zeroth (nominal) order. -/
def matte := exp (param.B 848 - Expo.gain / 2)

/-- Actual geometry and comparison.

Errors between the true and leading leaf coefficients; control
outside angle lanes (including vorticity on horizontal planes);
and through-probe compatibility and cost. The oscillation budget
is uniform through the watch. -/
structure Paint (b : ℝ) (f : Flight w 16) : Prop where
  near (t) (ht : t ∈ g.span) (x) (hx : x ∈ g.lanes) (θ) :
    ‖g.F (t, x, θ) - (panel f x).F 17 θ t‖ ≤ exp (-param.B 813) ∧
    ‖g.B (t, x, θ) - (panel f x).B 17 θ t‖ ≤ exp (-param.B 813)
  off (t) (ht : t ∈ g.span) (x) (hx : x ∈ g.W \ g.lanes) (θ) :
    ‖g.F (t, x, θ)‖ ≤ ShearAmplifier.cap 811.8 ∧ ‖g.B (t, x, θ)‖ ≤ ShearAmplifier.cap 811.8 ∧
    ‖g.B (t, x, θ) 0 1‖ ≤ exp (-param.B 813)
  saneF : ∀ z ∈ g.labels b, ∀ i j, StdBandR (fun x => Deck.cycle g.F z x i j)
  oscF : ∀ z ∈ g.here, ∀ x, ‖Deck.cycle g.F z x - g.F z‖ ≤ matte
  oscB : ∀ z ∈ g.here, ∀ x, ‖Deck.cycle g.B z x - g.B z‖ ≤ matte

/-- The imposed pulse has cheap vertical rate. -/
def Vertically (c : Call) : Prop :=
  ∃ b a, g.Symbol b Ship.boom a ∧ EqOn a c.pulse g.here

end

/-!
## Rough testing theorem

For the meaning of the low read (`Low`) and its rough analogue
(`Rough`), see Forward (`PressureFeedback.Relay.Reads`). We show a low read implies
the rough one (i.e. up to arbitrary vertical frequency cutoffs,
though paying more on the error). To avoid any circularity (the low
read itself wants inputs from geometry) we take only the score
and sector data, and we also give the chamber stability inputs
(`SoloKey` and `WeakKey`) needed to obtain low reads in RF.
-/

/-- What a cast permits for stability, with or without a `Low` theory. -/
structure UnderWay [Scale] [Params]
    (g : Deck) (b : ℝ) {w : World Index} (s : Score w 16) (f : Flight w 16) : Prop where
  solo : SoloKey g s f
  weak : WeakKey g g.stop s f
  rough {Y c} : Vertically g c → Low g b Y c → ∀ h, vert ≤ h → Rough g b h Y c

/-- Through either watch, on any cast. Also on the full watch, a
discounted stability estimate at high probe modes. -/
structure Ayes [Scale] [Params]
    (e : Ship) (g : Deck) (b : ℝ) {w' : World Index}
    (s' : Score w' 16) (f' : Flight w' 16) : Prop where
  full {w : World Index} {s : Score w 16} {f} : Cast e g b g.stop s' f' s f →
    UnderWay g b s f ∧ (∀ h, vert ≤ h → High g (fun x => e.focus (x 2)) h)
  skim {w : World Index} {s : Score w 16} {f} : Cast e g b e.early s' f' s f →
    UnderWay (g.skim e.early) b s f

/-- RR: for any time collar with clearance and actual geometry
as in `Paint`, these guarantees hold. One and the same checked
path handles all requests on either watch. -/
class RRTheory [Scale] [Params] : Prop where
  ayes : ∀
    {w' : World Index} {e : Ship} {g : Deck} {turn}
    (s' : Score w' 16) {f' : Flight w' 16},
    e.Ready g → Round e g turn f' →
    ∀ b, e.Clearance g b → Paint g b f' → Ayes e g b s' f'

end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
