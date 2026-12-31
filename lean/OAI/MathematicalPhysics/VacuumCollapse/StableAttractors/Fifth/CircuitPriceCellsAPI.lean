module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitProvenance

/-!
# Cell fields over a priced step

`PriceCells` applies on a step at a gate g (so on any `Cell` with this
root gate). On StepData:

* At work caps, we are within the disk for the Beam cell solver,
  with ample costs.
* Plots.
* `PowerLevel`: available cost on low fields (.bound, .driver, .rem).
  There is a general floor depending on zone. Lipschitz on priced inputs.
  Proof splits by whether duration vanishes (ordinary power exponents).
* Pump-only inputs generate zero weak outputs outside bank.
  In particular, no comparison launch at new slots there.
* Also provenance of a long relay receipt.

See `Circuit.Pricing`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K Cell Feed)

variable [Epoch]

/-- Criterion for a cost p (minus stepLoss) on corrections on cell c.
Used on slots of gates (not at the print vertices). -/
structure PowerLevel (p : ℝ) (g : ℋ Gate) (c : ℋ Cell) : Prop where
  short (_ : Cell.duration c = 0) :
    Ev (∀ i ∈ g.ins, (g.consumes i).strong = false → p ≤ (g.consumes i).price) ∨
    Ev (∀ i ∈ g.ins, p / 2 ≤ (g.consumes i).price)
  long (_ : Cell.duration c ≠ 0) (i : ℋ Addr)
      (_ : Ev (i ∈ g.links)) (_ : Ev (c = .flight (g.port i) c.ep))
      (_ : Ev (g.zone ≠ .bank)) :
    Ev (p / 2 ≤ (g.sends i).price)

/-- Step solves and field estimates on constituent cell. -/
structure StepCellRule (g : ℋ Gate) (c : ℋ Cell) : Prop where
  useAct {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hx : WorkCap x) :
    Ep.Fed c.inputs x (Ep.b - stepLoss + Cell.duration c) (c.useAct f (g.unprice u))

  useCmp {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hx : WorkCap x) :
    Ep.Fed c.inputs x (Ep.b - stepLoss + Cell.duration c) (c.useCmp f (g.unprice u))

  diskAct {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hx : WorkCap x) :
    Cell.disk c x (c.useAct f (g.unprice u))

  diskCmp {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hx : WorkCap x) :
    Cell.disk c x (c.useCmp f (g.unprice u))

  band {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hx : WorkCap x)
      {p : ℝ} (hp : PowerLevel p g c)
      {tag : Ep.FieldTag} (ht : tag.lowOnly) :
    (Cell.view c).Band 0 x (stepLoss - p) (c.run f (g.unprice u) tag).low

  bd {x q : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) {p : ℝ} (hp : PowerLevel p g c)
      {tag : Ep.FieldTag} (ht : tag.lowOnly) :
    (Cell.view c).Bd (stepLoss - p) (c.run f (g.unprice u) tag).low

  lip {x q z : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x q g f u) (d' : StepData x q g f' u')
      (hf : Ep.lfView.Bd (-z) (f - f'))
      (hu : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → K.TrPays z (u i - u' i))
      {p : ℝ} (hp : PowerLevel p g c)
      {tag : Ep.FieldTag} (ht : tag.lowOnly) :
    (Cell.view c).Bd (stepLoss - p - z)
      ((c.run f (g.unprice u) tag).low - (c.run f' (g.unprice u') tag).low)

  plot {m : PlotKind} {x q : ℝ} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
      (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x q g (f t) (u t))
      (hf : Ep.lfView.Plot m f)
      (hu : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → K.TrPlots m (fun t => u t i))
      (tag : Ep.FieldTag) :
    Ep.EntryPlots (Cell.view c) m (fun t => c.run (f t) (g.unprice (u t)) tag)

/-- Field pricing, and weak silence. -/
class PriceCells : Prop where
  cell {g : ℋ Gate} (hg : OnBoard g)
      {c : ℋ Cell} (hc : Ev c.Ok) (hv : Ev (c.vertex = .gate g.addr)) :
    StepCellRule g c

  floor {g : ℋ Gate} (hg : OnBoard g) {p : ℝ} (hp : Ev (p ≤ g.zone.floor))
      {c : ℋ Cell} :
    PowerLevel p g c

  bank {g : ℋ Gate} (hg : OnBoard g) (hb : Ev (g.zone = .bank))
      {p : ℝ} {c : ℋ Cell} :
    PowerLevel p g c

  cmp_null {x q : ℝ} {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (hz : Ev (g.zone ≠ .bank))
      (i : ℋ ℤ) {a : ℋ Addr} (ha : Ev (a ∈ g.outs)) :
    K.TrVanish ((Cell.flight (g.port a) i).useCmp f (g.unprice u) a)

  /-- Kill all rows at a new slot (including weak silence). -/
  step_null {x q : ℝ} {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x q g f u) (i : ℋ ℤ)
      {a : ℋ Addr} (ha : Ev (a ∈ g.links))
      (w : ℋ (Addr → Prop))
      (hr : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = a →
        ∃ j, w ((g.recipe.row k).leaf j)))
      (hu : ∀ b : ℋ Addr, Ev (b ∈ g.ins) → Ev (w b) → K.TrVanish (u b)) :
    K.TrVanish (g.step f i u a)

  /-- A long relay receipt has quantitative provenance. With pump
  inputs costing −1, signal costing c−1, nominal output target p
  (allowed if p + row gain exponent ≤ c+1), realize the linear
  fundamental output by passage from a launch costing p + duration
  (up to fixed 1000 loss). -/
  leg {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ) {k a : ℋ Addr} (link : RelayLink g k a)
      {f : ℋ LF} {u : ℋ Feed} (d : StepData 0.051 (-1) g f u)
      {c p : ℝ} {v : ℋ Profile} (hv : K.Rapid (0.051 - Ep.a) (c - 1) v)
      (gain : Ev (p + g.gainExp k ≤ c + 1))
      (lag : Ev (2.02 * Ep.b ≤ Ep.delay (g.shift (g.recipe.row k).out))) :
    Provenance (g.sends (g.recipe.row k).out) f (i + g.shift (g.recipe.row k).out)
      p (g.pricedRelay f i k a 1 u v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
