module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Hooks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic

/-!
# Main writing segment with a tangent signal

Paper IV §§GI, GM. For billing purposes in the slot ledger,
cut the Main replay right after
writing. Apart from exterior quantities it consumes a **cue** —
the sum of a bias and an actuator term. In its tangent we account
for the bias replay and treat the actuator term as an insertion.

The differentiated path through the gates is recorded explicitly.
All equations are on the model ports (cf. the Game).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.WakeConstruction

open Analysis.AsymptoticField RegularStages CapsuleExposure Activation Set
open scoped FastCol

variable [Scale] [p : Params] [Width]

section
variable [Gates]

abbrev Cargo := CascadeTransport.Direct .pass

/-- Prefix through ignition. `q` is the bias tangent. -/
def Spark (s : Tags .early) (a : Dot Sky.X) (v : Dot Cargo.X) (F : Dot Fax.X)
    (w : Dot (Qty .data).X) (q : Cue.X) : Prop :=
  ∃ e b h d,
    (Gates.enter .early).At ⦗a, v.r.r⦘ e ∧
    (Gates.survey .early (.bank .early)).At ⦗a, e, v.l.l⦘ (Dot.l b) ∧
    (Gates.survey .early .data).At ⦗a, e, v.l.r⦘ (Dot.r b) ∧
    (Gates.flash .early s).At ⦗a, b⦘ h ∧
    (Gates.wand s.2).At ⦗a, h⦘ w ∧
    (Gates.dial .early s.1).At ⦗a, h⦘ d ∧
    F = e + h ∧
    q = (2 : 𝓡) • ControllerOperation.bias Width.panel d.l.vel

variable [Screens] [Palette]

/-- Through writing, with fixed base cue and tangent insertion `ξ`. -/
def Spin (s : Tags .early) (zval : Cue.X) (a : Dot Sky.X) (v : Dot Cargo.X) (ξ : Cue.X)
    (F : Dot Fax.X) (M : Dot Wake.X) : Prop :=
  ∃ g w q z f,
    Spark s a v g w q ∧
    Dot.val z = zval ∧
    Dot.vel z = q + ξ ∧
    Palette.run.At ⦗a, w, z⦘ ⦗f, M⦘ ∧
    F = g + f

theorem Spin.unique {s zval a v ξ F M F' M'}
    (h : Spin s zval a v ξ F M) (h' : Spin s zval a v ξ F' M') :
    F = F' ∧ M = M' := by
  obtain ⟨g, w, q, z, f, ⟨e, b, t, d, E, L, R, H, W, D, rfl, rfl⟩, hzv, hzd, p, rfl⟩ := h
  obtain ⟨g', w', q', z', f', ⟨e', b', t', d', E', L', R', H', W', D', rfl, rfl⟩, hzv', hzd',
    p', rfl⟩ := h'
  obtain rfl := E.unique E'
  obtain rfl : b = b' :=
    congrArg₂ Dot.pair (L.unique L') (R.unique R')
  obtain rfl := H.unique H'
  obtain rfl := W.unique W'
  obtain rfl := D.unique D'
  obtain rfl : z = z' := Prod.ext (hzv.trans hzv'.symm) (hzd.trans hzd'.symm)
  have out := p.unique p'
  obtain rfl : f = f' := congrArg Dot.l out
  exact ⟨rfl, congrArg Dot.r out⟩

end

/-!
## Through-weather prices at the writing gate

Half-open cuts. Smoothness scale Eo/Et/Eo, switching as the
gate writes the spectator copies. This and the degree of inscription
precision are weak admissibility requirements; they are adequate by
the positive margins in the solver bills.
-/

section
abbrev Tm := Hyper ℝ

abbrev rate (t : Tm) : ℝ :=
  if 0.159 ≤ t ∧ t < 0.173 then Expo.memSpec else Expo.memOrd

abbrev weather (n : ℝ) (t : Tm) :=
  Real.exp (-Expo.visc - n * rate t)

/-- Weather criterion for eligibility. Only uses post-ignition
window and viscosity (second factor). -/
structure Calm (a : Sky.X) : Prop where
  velocity (t) : t ∈ Ico 0.147 0.18 → ‖SmTime.trace a.1 t‖ ≤ weather 4 t
  viscosity : ‖a.2.2 - 1‖ ≤ Real.exp (-4 * Expo.memSpec)

/-- Strong emission price. -/
def Light (F : Fax.X) : Prop :=
  ∀ t, ‖SmTime.trace F t‖ ≤ weather 70 t

variable [Screens] [Gates] [Palette]

/-- Writer qualifications and base prices. -/
class Paid : Prop where
  ok {x} : (Gates.wand Palette.bits).Ok x → ∀ {a z}, Calm a → cmag z ≤ 8 →
    Palette.run.Ok (a, (Gates.wand Palette.bits).out x, z)
  light {x} : Palette.run.Ok x → Light (Palette.run.out x).1
  cue {x} : Palette.run.Ok x → cmag x.2.2 ≤ 9

end

variable [Screens]

/-- Stability budget. -/
class Cheap [Palette] : Prop where
  reg : Palette.run.Reg (Budget.fee 900)
  bound {x} : Palette.run.Ok x → ‖Palette.run.out x‖ ≤ Budget.fee 900

/-!
## Segmented probe receipts on the writing segment

Paper IV §§GI, GM. For the cost probes in the ledger we cut fees
**before** any post-writing evolution; the chamber activation
payload is the connecting datum. The gain jump between ordinary
and spectator memory scales here is important. All hypotheses
on the environment velocity are only on its trace in the segment
itself.
-/

abbrev gain (t : Tm) :=
  Real.exp (Expo.visc + 6 * if t < 0.173 then Expo.memSpec else Expo.memOrd)

abbrev tiny := Real.exp (-p.B 589)
abbrev allowance := Real.exp (p.B 998.6)
abbrev request := Real.exp (p.B 990)

abbrev window := Ico (0.13 : Tm) 0.18

def Emits (I : Set Tm) (F : Fax.X) : Prop :=
  ∀ t, t ∉ I → SmTime.trace F t = 0

variable (dS : Cue.X → Wake.X → Prop)

/-- Receipt on the **dotted (velocity)** inputs and outputs.
`bright` covers Sun, Moon and Lion. `ash` records an erasure and covers
the pure chamber arrival fee. `dS` is the slope-dose predicate on an
actuator cue and payload slope. -/
structure SpinGrade (a : Sky.X) (v : Cargo.X) (ξ : Cue.X) (F : Fax.X) (M : Wake.X) : Prop where
  emits : Emits window F
  quiet : v = 0 → (∀ t ∈ Ico 0.13 0.144, SmTime.trace a.1 t = 0) →
    a.2.1 = 0 → ∀ t < 0.144, SmTime.trace F t = 0
  blank : v = 0 → ξ = 0 → (∀ t ∈ window, SmTime.trace a.1 t = 0) →
    a.2 = 0 → F = 0 ∧ M = 0
  ash : ξ = 0 → ‖v‖ ≤ Real.exp (Expo.visc + 5.4 * Expo.memOrd) →
    (∀ t ∈ window, ‖SmTime.trace a.1 t‖ ≤ allowance) →
    ‖a.2‖ ≤ allowance → (∀ t ∈ Ico 0.147 0.18, SmTime.trace a.1 t = 0) →
    a.2.2 = 0 → (∀ t, ‖SmTime.trace F t‖ ≤ tiny) ∧ M = 0
  bright : v = 0 →
    (∀ t ∈ window, gain t * ‖SmTime.trace a.1 t‖ ≤ allowance) →
    ‖a.2‖ ≤ Real.exp (-0.004 * Expo.visc) → ‖ξ‖ ≤ request →
    (∀ t, gain t * ‖SmTime.trace F t‖ ≤ tiny) ∧
      ∀ ζ, ‖ζ - ξ‖ ≤ Real.exp (-Expo.memOrd) → dS ζ M

/-- Base and tangent guides. -/
def Receipt [Gates] [Palette] : Prop :=
  ∀ ⦃s zval a v ξ F M⦄, Spin s zval a v ξ F M →
    Light F.val ∧ Emits window F.val ∧ SpinGrade dS a.vel v.vel ξ F.vel M.vel

/-!
## Input: receipt after ignition

On the Writer itself we expose the combined notch probe—one price
covers all three of Sun, Moon and Lion—without hypothesis of
preceding Spark. Also zero and erasure bills. The combined estimate
uses Cauchy on writing signals with the gate's inscription and cue
explicit; importantly the early probe gain is needed even in
ordinary sessions, before the spectator wave.
-/

abbrev notch :=
  Real.exp (6 * Expo.memOrd - 6 * Expo.memSpec)

abbrev intakes := Ico (0.147 : Tm) 0.18
abbrev paint := Ico (0.153 : Tm) 0.18

structure PaintGrade (a : Sky.X) (w : (Qty .data).X) (z : Cue.X)
    (F : Fax.X) (M : Wake.X) : Prop where
  dark : w = 0 → z = 0 → (∀ t ∈ intakes, SmTime.trace a.1 t = 0) →
    a.2.2 = 0 → F = 0 ∧ M = 0
  bright : ‖w‖ ≤ notch → ‖z‖ ≤ request →
    (∀ t ∈ intakes, gain t * ‖SmTime.trace a.1 t‖ ≤ allowance) →
    ‖a.2.2‖ ≤ Real.exp (-0.004 * Expo.visc) →
    (∀ t, gain t * ‖SmTime.trace F t‖ ≤ tiny) ∧
      ∀ ζ, ‖ζ - z‖ ≤ Real.exp (-Expo.memOrd) → dS ζ M

def Paints [Palette] : Prop :=
  ∀ ⦃a w z F M⦄, Palette.run.At ⦗a, w, z⦘ ⦗F, M⦘ →
    PaintGrade dS a.vel w.vel z.vel F.vel M.vel

end StableCascade.WakeConstruction

end

end OAI.MathematicalPhysics.NavierStokes
