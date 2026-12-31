module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.MomentUpgradeOnInterval
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload

/-!
# Chamber logbook certificate

For the GT argument of Paper IV, chambers maintain books on their
*full* vorticity evolution across the movement cuts. Although built
anew each time at model velocity representatives, a common book
serves all their field records. This way a time rate is earned for
a trace on a whole interval, not just up to moving knots.

The arrows use common weather but need not be otherwise linked
(no requirement that outputs feed subsequent inputs).
Outcomes:

* a book for Minus and a book for just through ignition in Main;
* a book for the full writing interval in Main, including activation
  payload agreement at the endpoint (for continuing after writing).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Aura

open ResponseSwitch (Phase)
open Concert Concert.Movement CapsuleExposure Analysis.AsymptoticField
open scoped FastVector FastNormed

variable [Scale] [p : Params]

abbrev groundNu : 𝓡 := (cpowN Expo.visc ^ 2)⁻¹

def budget : Phase → ℝ
  | .late => Real.exp (p.S 144)
  | .early => Real.exp (p.S 209)

def clearance : Phase → RepresentativeSequence ℝ
  | .late => (scalePower (p.S 145))⁻¹
  | .early => (scalePower (p.S 210.6))⁻¹

/-- Represents an interval's book at any velocity representatives.
The length, period and endpoints are raw exact. -/
structure Segment [Overture] (ph : Phase) (a b : ℝ)
    (v : ∀ i, Bell.raw i) (r : ExchangeMoments.Reel) : Prop where
  start : r.a = fun _ => a
  finish : r.b = fun _ => b
  period : r.L = scalePower (p.S 218)
  climate : Ev i, ∀ t ∈ Set.Ico (r.a i) (r.b i), r.H i t =
    (score ph i).H t + ⇑(v i t)
  logs : ExchangeMoments.Logs r
  fees : ExchangeMoments.Fees r (budget ph) groundNu 1

/-- A book from entry. -/
abbrev Book [Overture] (ph : Phase) := Segment ph (Movement.start ph .entry)

/-- Through a movement the echo represents the field.
Outside the movement the field is blank. Also, extra spatial order for GT. -/
structure Echo (ph : Phase) (m : Movement) (r : ExchangeMoments.Reel) (f : Fax.X) : Prop where
  zero {t} : t ∉ Set.Ico (Hyper.std (start ph m)) (Hyper.std (finish ph m)) →
    SmTime.trace f t = 0
  plays : ∃ g : ∀ i, Fax.raw i,
    Represents g f ∧ PolyGrowth (fun i => (g i).order 1000201) ∧
    (Ev i, ∀ t ∈ slot ph m, ⇑(g i t) = r.echo (clearance ph) i t)

omit [Scale] p in
theorem spacing (ph m) : start ph m < finish ph m ∧ finish ph m - start ph m ≤ 1 := by
  cases ph <;> cases m <;> norm_num [start, finish]

section

variable [Width] [Gates]

/-- Valid entry and flash values. -/
structure Pair (ph : Phase) (w : (Weather ph).X) (a b : Fax.X) : Prop where
  entry : ∃ k, (Gates.enter ph).Ok (w, k) ∧
    (Gates.enter ph).out (w, k) = a
  forge : ∃ s k, (Gates.flash ph s).Ok (w, k) ∧
    (Gates.flash ph s).out (w, k) = b

/-- Also a valid exposure. -/
structure Triple (w : Fog.X) (a b c : Fax.X) : Prop extends Pair .late w a b where
  exit : ∃ k, Gates.expose.Ok (w, k) ∧ (Gates.expose.out (w, k)).1 = c

class Claims [Overture] : Prop where
  minus {w a b c} :
    Triple w a b c → ∀ v, Represents v w.1 →
    ∃ r, Book .late 0.055 v r ∧ Echo .late .entry r a ∧
      Echo .late .forge r b ∧ Echo .late .exit r c
  start {w a b} :
    Pair .early w a b → w.2 = (1, 1) → ∀ v, Represents v w.1 →
    ∃ r, Book .early 0.153 v r ∧ Echo .early .entry r a ∧ Echo .early .forge r b

end

/-! ## Through writing -/

open Activation WakeConstruction

variable [Screens]

/-- For restarting from representative activation payloads. -/
def Edge (j : RepresentativeSequence (R3 → R3)) (M : Wake.X) : Prop :=
  ∀ u : ∀ i, R.Mesh i, Represents u M → ∀ x : RepresentativeSequence R3,
    Rapid (fun i => j i (x i) - curl (u i) (x i))

variable [Width] [Gates] [Palette]

structure Trio (w : Sky.X) (a b c : Fax.X) (M : Wake.X) : Prop extends Pair .early w a b where
  exit : ∃ k, Palette.run.Ok (w, k) ∧ Palette.run.out (w, k) = (c, M)

class Crest [Overture] : Prop where
  main {w a b c M} :
    Trio w a b c M → w.2 = (1, 1) → ∀ v, Represents v w.1 →
    ∃ r, Book .early 0.180 v r ∧ Echo .early .entry r a ∧ Echo .early .forge r b ∧
      Echo .early .exit r c ∧ Edge (fun i => r.J i (r.b i)) M

end StableCascade.Aura

end

end OAI.MathematicalPhysics.NavierStokes
