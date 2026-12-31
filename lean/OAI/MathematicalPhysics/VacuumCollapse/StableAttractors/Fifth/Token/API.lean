module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Check
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitActiveAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Token properties

* `LinearLaw` for the linear token and line drive. Sharp on low-cap
  inputs (`Dac.Low` for LF, `Token.band` for payload).
* `Delivery`: with program plugged and appropriate LF, through
  high precision the DAC outputs that drive. Thus transfer along
  the line through full nonlinear steps (see the line `transit`
  and `Transport` estimates).
* `Active` bundles the token properties, including **exact**
  nominal prescription near the label center.

Prices include all effects. In particular we can afford a payload
even of cost −10⁸, as that cost improved by `reserve` is positive.
The payload and delivery use **output** epoch. The DAC output (`leaf`,
before amplification) then uses epoch offset −`ticks`.

See `Token.Theorem` for `Token.active`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Price

open Ep (K RefTime)

variable [Epoch]

/-- Payload width cap upper bound. -/
@[price_unfold] def band : ℝ := 0.2 * Ep.m

/-- Payload cost lower bound for actual programming. -/
@[price_unfold] def minimum : ℝ := -(10^8)

abbrev Scalar := X 3 → ℂ
abbrev Op := LF → ℤ → Scalar → Profile

/-- Linear token contract, parametrized by possible label and price
change (to include `drive`). `A` maps payload labels to the readout's
labeling; for token delivery we use the identity. -/
structure LinearLaw (s : ℋ Socket) (A : ℋ (Mat 3)) (r : ℝ) (T : ℋ Op) : Prop where
  fit {v : ℝ} {f : ℋ LF} (hv : Dac.Low v) (hf : Dac.SharpLF v f)
      (i : ℋ ℤ) {d c : ℝ} (hd : 0 ≤ d) (hle : d ≤ band)
      {F : ℋ Scalar} (hF : Target d c F) :
    Fit s 0.95 (max d v) (c + r) (T f i F)

  add {v : ℝ} {f : ℋ LF} (hv : Dac.Low v) (hf : Dac.SharpLF v f)
      (i : ℋ ℤ) {c c' : ℝ} {F G : ℋ Scalar}
      (hF : Target band c F) (hG : Target band c' G) :
    K.Similar (T f i (F + G)) (T f i F + T f i G)

  smul {v : ℝ} {f : ℋ LF} (hv : Dac.Low v) (hf : Dac.SharpLF v f)
      (i : ℋ ℤ) {c : ℝ} {F : ℋ Scalar} (hF : Target band c F)
      {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (T f i (z • F)) (z • T f i F)

  sync {v : ℝ} {f f' : ℋ LF} (hv : Dac.Low v)
      (hf : Dac.SharpLF v f) (hf' : Dac.SharpLF v f')
      {τ : RefTime} (h : τ.Agrees Ep.lfView f f')
      (i : ℋ ℤ) (hi : τ.has (Ep.mark i))
      {c : ℝ} {F : ℋ Scalar} (hF : Target band c F) :
    K.Similar (T f i F) (T f' (i + τ.epochs) F)

  local_zero {v : ℝ} {f : ℋ LF} (hv : Dac.Low v) (hf : Dac.SharpLF v f)
      (i : ℋ ℤ) {c : ℝ} {F : ℋ Scalar} (hF : Target band c F)
      (x : ℋ (X 3))
      (h : ∀ y : ℋ (X 3), K.Bd (-Dac.M) (y - x) → K.Negl (F y)) :
    K.Negl (T f i F (A.mv x))

  plot {v : ℝ} (hv : Dac.Low v) {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ z : ℋ ℝ, K.PlotDom m z → Dac.SharpLF v (f z))
      (hp : Ep.lfView.Plot m f)
      (i : ℋ ℤ) {c : ℝ} {F : ℋ (ℝ → Scalar)}
      (hF : ∀ z : ℋ ℝ, K.PlotDom m z → Target band c (F z))
      (h : K.Plots m F) :
    K.Plots m (fun z => T (f z) i (F z))

  translate {v : ℝ} (hv : Dac.Low v) {f : ℋ (ℝ → LF)}
      (hf : ∀ z : ℋ ℝ, K.Bd 0 z → Dac.SharpLF v (f z))
      (hp : Ep.lfView.Plot .arc f)
      (i : ℋ ℤ) {c : ℝ} {F : ℋ (ℝ → Scalar)}
      (hF : ∀ z : ℋ ℝ, K.Bd 0 z → Target band c (F z))
      (w : ℋ (X 3)) (hw : K.Fine v w)
      (h : K.Plots .arc (fun z x => F z (x + z • w))) :
    K.Plots .arc (fun z x => T (f z) i (F z) (x + z • A.mv w))

/-- Actual transmission, having programmed the leaf DAC. -/
structure Delivery (t : ℋ Token) (F : ℋ (ℤ → Scalar)) (r : ℋ Run) : Prop where
  runs : HasSupply t.line.layout t.line.program r

  caps {d : ℝ} (hd : Dac.High d) (hf : Dac.FullLF d r.lf) :
    TapeOK (d + Ep.a) (-runBudget) (r.take t.leaf) ∧
    TapeOK (d + Ep.a) (-runBudget) (r.give t.out)

  drive {v : ℝ} (hv : Dac.Low v) (hf : Dac.FullLF v r.lf)
      (i : ℋ ℤ) :
    K.TrPays (100 * Ep.s) (r.take t.leaf (i - ticks) -
      fundamental (t.drive r.lf i (F (i % Ep.B))))

  gain {v : ℝ} (hv : Dac.Low v) (hf : Dac.FullLF v r.lf)
      (i : ℋ ℤ) :
    K.TrPays (90 * Ep.s) (r.give t.out i - t.gain r.lf i (F (i % Ep.B)))

  linear {v : ℝ} (hv : Dac.Low v) (hf : Dac.FullLF v r.lf)
      (i : ℋ ℤ) {p : ℝ} (hp : Ev (p ≤ t.out.price)) :
    K.TrPays (p - lineLoss) (r.give t.out i -
      fundamental (t.linear r.lf i (F (i % Ep.B))))

/-- Main token result. -/
structure Active (t : ℋ Token) : Prop where
  pass : Pass t
  installed : Installed t.layout
  chain : Relay.ActiveLine t.line

  linear : LinearLaw t.out (Mat.one 3) 0 t.linear
  drive : LinearLaw t.leaf t.line.pull reserve t.drive

  radius : K.Mag 0 t.radius
  positive : Ev (0 < t.radius)
  mask : Target 0 0 t.unit
  support : Local t t.unit
  one : Ev (∀ x, ‖x‖ ≤ t.radius / 2 → t.unit x = 1)

  provenance {v : ℝ} (hv : Dac.Low v) {f : ℋ LF} (hf : Dac.SharpLF v f)
      (i : ℋ ℤ) {c : ℝ} {F : ℋ Scalar} (hF : Target band c F) :
    Provenance t.out f i c (t.linear f i F)

  nominal (i : ℋ ℤ) {c : ℝ} {F : ℋ Scalar} (hF : Target band c F)
      (x : ℋ (X 3)) (hx : Ev (‖x‖ ≤ t.radius)) :
    K.Negl (t.out.pos (t.linear 0 i F) x - F x)

  nominal_local (i : ℋ ℤ) {c : ℝ} {F : ℋ Scalar} (hF : Target band c F)
      (h : Local t F) :
    K.Similar (t.out.pos (t.linear 0 i F)) F

  cert {F : ℋ (ℤ → Scalar)}
      (h : ∀ i : ℋ ℤ, Target band minimum (F i)) :
    Cert t.layout (t.program F)

  delivers {F : ℋ (ℤ → Scalar)}
      (h : ∀ i : ℋ ℤ, Target band minimum (F i))
      {r : ℋ Run} (hr : HasSupply t.layout (t.program F) r) :
    Delivery t F r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
