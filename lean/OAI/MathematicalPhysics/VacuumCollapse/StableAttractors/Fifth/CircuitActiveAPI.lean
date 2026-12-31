module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitActive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitProvenance
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Relay line estimates

`ActiveLine` includes the stock of pumps and estimates for

* `transfer`: linear transmission (`Propagation`),
* `weight` etc: central comparison multiplier (`MaskLaw`),
* `send`: actual nonlinear transmission (`Transport`).

In particular:

* Sharp split bounds on linear transmission at slow caps,
  including central comparison in `Fit`.
* Locality at screen scale and analytic covariance under translation.
* The actual transmission on the input in an execution of the line.
* High-cost accuracy of linear transmission when input is near
  fundamental. Works regardless of cheap pumps.

Here using **width** cap convention d, so a+d is ordinary cap.
The epoch argument of computations is at line input.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Price

variable [Epoch]

/-- Internal budget for transiting a line starting at `gainBudget`
(less than `stepBudget`). -/
@[price_unfold] def lineBudget : ℝ := Epoch.big 21200000

/-- Coarse bound on Lipschitz, approximation or transmission losses
over a line. -/
@[price_unfold] def lineLoss : ℝ := Epoch.big 23000000

namespace Relay

open Ep (K RefTime)

/-- Line-disk LF input. -/
abbrev Light (d : ℝ) (f : ℋ LF) :=
  Ep.LFGood (d + Ep.a) 1.005 f

@[price_unfold] def topCap := 0.051 - Ep.a

/-- The mask for linear transmission along the chain. -/
structure MaskLaw (L : ℋ Line) : Prop where
  pull : K.Bd 0 L.pull
  det : K.Lo 0 L.pull.det
  inv : K.Bd 0 L.pull.inv
  triangular : Ev (∀ y, L.weight y .neg .pos = 0)
  rapid (o i : Hel) : K.Rapid 0 0 (fun y => L.weight y o i)
  center (h : Ev (∀ j < L.count, (L.cfg j).amp ≠ 0)) :
    K.Lo 0 (L.weight 0 .pos .pos)

/-- Transfer including any reserve. -/
structure Propagation (L : ℋ Line) (k : ℋ ℤ) : Prop where
  rapid {d : ℝ} (hd : 0 ≤ d) (hle : d ≤ topCap)
      {f : ℋ LF} (hf : Light d f) {c : ℝ} {v : ℋ Profile} (hv : K.Rapid d c v) :
    K.Rapid d (c - lineLoss) (L.transfer f k v)

  add {f : ℋ LF} (hf : Light topCap f)
      {c c' : ℝ} {v w : ℋ Profile}
      (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w) :
    K.Similar (L.transfer f k (v + w)) (L.transfer f k v + L.transfer f k w)

  smul {f : ℋ LF} (hf : Light topCap f)
      {c : ℝ} {v : ℋ Profile} (hv : K.Rapid topCap c v)
      {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (L.transfer f k (z • v)) (z • L.transfer f k v)

  sync {f f' : ℋ LF} (hf : Light topCap f) (hf' : Light topCap f')
      {τ : RefTime} (h : τ.Agrees Ep.lfView f f')
      (hk : τ.has (Ep.mark (k + L.ticks)))
      {c c' : ℝ} {v w : ℋ Profile}
      (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w)
      (he : K.Similar v w) :
    K.Similar (L.transfer f k v) (L.transfer f' (k + τ.epochs) w)

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
      (hp : Ep.lfView.Plot m f)
      {c : ℝ} {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid topCap c (v t))
      (h : K.Plots m v) :
    K.Plots m (fun t => L.transfer (f t) k (v t))

  translate {d : ℝ} (hd : 0 ≤ d) (hle : d ≤ topCap)
      {f : ℋ (ℝ → LF)} (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Light d (f t))
      (hp : Ep.lfView.Plot .arc f)
      {c : ℝ} {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.Bd 0 t → K.Rapid topCap c (v t))
      {z : ℋ (X 3)} (hz : K.Fine d z)
      (h : K.Plots .arc (fun t y => v t (y + t • L.pull.mv z))) :
    K.Plots .arc (fun t y => L.transfer (f t) k (v t) (y + t • z))

  screen {f : ℋ LF} (hf : Light (Ep.χ / 4) f)
      {c : ℝ} {v : ℋ Profile} (hv : K.Rapid (Ep.χ / 4) c v)
      {x : ℋ (X 3)} (h : ∀ y : ℋ (X 3), K.Bd (-(Ep.χ / 8)) (y - L.pull.mv x) →
        K.Negl (v y)) :
    K.Negl (L.transfer f k v x)

  sharp {δ d c : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 0.95)
      (hd : 0 ≤ d ∧ d ≤ Ep.χ / 5)
      {f : ℋ LF} (hf : Light d f)
      {v : ℋ Profile} (hv : Fit L.input δ d c v) :
    Fit L.output δ d c (K.val ^ (-L.extra) • L.transfer f k v) ∧
    Fit L.output δ d (c + 10^(-7 : ℤ) * Ep.a)
      (K.val ^ (-L.extra) • L.transfer f k v -
       L.output.mount (L.pointwise (L.input.read v)))

  provenance {δ d c : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 0.95)
      (hd : 0 ≤ d ∧ d ≤ Ep.χ / 5)
      {f : ℋ LF} (hf : Light d f)
      {v : ℋ Profile} (hv : Fit L.input δ d c v)
      {p : ℝ} (hp : Ev (p ≤ c - L.extra)) :
    Provenance L.output f (k + L.ticks) p (L.transfer f k v)

/-- Input trace on the coarse disk at width cap d. -/
abbrev Allowed (d : ℝ) (v : ℋ HTrace) := Ep.Safe d (-gainBudget) v

/-- Nonlinear transmission. Interior estimates included. -/
structure Transport (L : ℋ Line) (k : ℋ ℤ) : Prop where
  safe {d : ℝ} (hd : 0 ≤ d) (hle : d ≤ topCap)
      (hw : 1.1 * Ep.z ≤ d + Ep.a ∨ Ev L.output.zone.Supply)
      {f : ℋ LF} (hf : Light d f)
      {v : ℋ HTrace} (hv : Allowed d v)
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    Ep.Safe d (-lineBudget) (L.flow f k v j)

  real {f : ℋ LF} (hf : Light topCap f)
      {v : ℋ HTrace} (hv : Allowed topCap v)
      (h : K.TrReal v)
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrReal (L.flow f k v j)

  zero {f : ℋ LF} (hf : Light topCap f)
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrVanish (L.flow f k 0 j)

  lip {f f' : ℋ LF} (hf : Light topCap f) (hf' : Light topCap f')
      {v w : ℋ HTrace} (hv : Allowed topCap v) (hw : Allowed topCap w)
      {c : ℝ} (hg : Ep.lfView.Bd (-c) (f - f')) (hc : K.TrPays c (v - w))
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrPays (c - lineLoss) (L.flow f k v j - L.flow f' k w j)

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
      (hp : Ep.lfView.Plot m f)
      {v : ℋ (ℝ → HTrace)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → Allowed topCap (v t))
      (h : K.TrPlots m v)
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrPlots m (fun t => L.flow (f t) k (v t) j)

  sync {f f' : ℋ LF} (hf : Light topCap f) (hf' : Light topCap f')
      {τ : RefTime} (h : τ.Agrees Ep.lfView f f')
      {v w : ℋ HTrace} (hv : Allowed topCap v) (hw : Allowed topCap w)
      (he : K.TrSimilar v w)
      {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) (hi : τ.has (Ep.mark (k + L.elapsed j))) :
    K.TrSimilar (L.flow f k v j) (L.flow f' (k + τ.epochs) w j)

  approx {f : ℋ LF} (hf : Light topCap f)
      {v : ℋ HTrace} (hv : Allowed topCap v) (h : K.TrReal v)
      {w : ℋ Profile} {c : ℝ} (hw : K.Rapid topCap c w)
      {p : ℝ} (hi : Ev (p ≤ L.input.price)) (ho : Ev (p ≤ L.output.price))
      (near : K.TrPays p (v - fundamental w)) :
    K.TrPays (p - lineLoss) (L.send f k v - fundamental (L.transfer f k w))

/-- Master-pump guarantees available for this hop. -/
structure ActiveHop (h : ℋ Hop) : Prop where
  pass : HopPass h
  installed : Installed h.layout
  pump (i : Bool) :
    Master.Provides (h.bank i) (h.pump i) (h.cfg.target i) ⟨h.source i, h.fuel i, h.goal i⟩

/-- Line stocked and running. -/
structure ActiveLine (L : ℋ Line) : Prop where
  pass : LinePass L
  installed : Installed L.layout
  mask : MaskLaw L
  hop {j : ℋ ℕ} : Ev (j < L.count) → ActiveHop (L.hop j)
  propagate (k : ℋ ℤ) : Propagation L k
  transport (k : ℋ ℤ) : Transport L k

  cert : Ev (¬L.output.Osc) → Cert L.layout L.program
  bank : PlugCert .bank L.layout L.program

  sent {r : ℋ Run} (hr : HasBank L.layout L.program r)
      (k : ℋ ℤ) :
    K.TrSimilar (r.give L.output (k + L.ticks))
      (L.send r.lf k (r.take L.input k))

  transit {r : ℋ Run} (hr : HasBank L.layout L.program r)
      (k : ℋ ℤ) {j : ℋ ℕ} (hj : Ev (j < L.count))
      {a : ℋ Addr} (ha : Ev (a ∈ (L.hop j).gate.ins)) :
    K.TrSimilar (r.input (L.hop j).gate (k + L.elapsed j) a)
      ((L.hop j).feed r.lf (k + L.elapsed j) (L.flow r.lf k (r.take L.input k) j) a)

end Relay

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
