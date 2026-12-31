module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitLocus

/-!
# Price estimates

See `Circuit.Pricing` for the theorem `pricing`.

* `Pricing.step hg i hb` applies at a link of an installed gate.
  For step-budget losses, costing c on inputs with c ≤ -rowSlack
  gives cost 8c (at work caps). Lipschitz. Close to bare row sum
  at tones, with error costing a whole receipt/input price
  (up to stepLoss).
* `Pricing.relay hg i hl hn` for a relay. Complex linear transfer.
  A better error for this approximation: use receipt/signal price,
  even if pumps as cheap as b.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K Feed RefTime)

variable [Epoch]

/-- Priced step estimates at a gate, epoch and link label. -/
structure StepRule (g : ℋ Gate) (i : ℋ ℤ) (b : ℋ Addr) : Prop where
  safe {x c : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x c g f u) (hx : WorkCap x) (hc : c ≤ -rowSlack) :
    Ep.Safe (x - Ep.a) (8 * c) (g.step f i u b)

  real {x c : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrReal (u a)) :
    K.TrReal (g.step f i u b)

  sync {x c : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x c g f u) (d' : StepData x c g f' u')
      {τ : RefTime} (he : τ.Agrees (Ep.rootView (.gate g.addr) i) f f')
      (hi : τ.has (Ep.mark (i + g.shift b)))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrSimilar (u a) (u' a)) :
    K.TrSimilar (g.step f i u b) (g.step f' (i + τ.epochs) u' b)

  plot {m : PlotKind} {x c : ℝ} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
      (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
      (hf : Ep.lfView.Plot m f)
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrPlots m (fun t => u t a)) :
    K.TrPlots m (fun t => g.step (f t) i (u t) b)

  lip {x c z : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x c g f u) (d' : StepData x c g f' u')
      (hf : Ep.lfView.Bd (-z) (f - f'))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrPays z (u a - u' a)) :
    K.TrPays (z - stepLoss) (g.step f i u b - g.step f' i u' b)

  bare {x c : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {p : ℝ} (hi : Ev (∀ a ∈ g.ins, p ≤ (g.consumes a).price))
      (ho : Ev (p ≤ (g.sends b).price))
      {n : ℋ ℤ} (hn : Ep.Tone n) :
    K.Pays (p - stepLoss) (g.step f i u b n - g.bareSum f i u b n)

/-- Linear signal estimates for a relay. -/
structure RelayRule (g : ℋ Gate) (i : ℋ ℤ) (k a : ℋ Addr) (n : ℋ ℤ) : Prop where
  step {x c : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {p : ℝ} (hi : Ev (p ≤ (g.consumes a).price))
      (ho : Ev (p ≤ (g.sends (g.recipe.row k).out).price)) :
    K.Pays (p - stepLoss)
      (g.step f i u (g.recipe.row k).out n -
       g.pricedRelay f i k a n u ((g.recipe.row k).read n u a))

  bare {x c p : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {v : ℋ Profile} (hv : K.Rapid (0.051 - Ep.a) p v) :
    K.Pays (p + Ep.b - stepLoss)
      (g.pricedRelay f i k a n u v - g.gain k • g.rawBare f i k n
        (Function.update ((g.recipe.row k).read n u) a v))

  rapid {x c p : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      (hx : WorkCap x) {v : ℋ Profile} (hv : K.Rapid (x - Ep.a) p v) :
    K.Rapid (x - Ep.a) (p - stepLoss) (g.pricedRelay f i k a n u v)

  add {x c p p' : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {v w : ℋ Profile} (hv : K.Rapid (0.051 - Ep.a) p v)
      (hw : K.Rapid (0.051 - Ep.a) p' w) :
    K.Similar (g.pricedRelay f i k a n u (v + w))
      (g.pricedRelay f i k a n u v + g.pricedRelay f i k a n u w)

  smul {x c p t : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {v : ℋ Profile} (hv : K.Rapid (0.051 - Ep.a) p v)
      {z : ℋ ℂ} (hz : K.Bd t z) :
    K.Similar (g.pricedRelay f i k a n u (z • v))
      (z • g.pricedRelay f i k a n u v)

  sync {x c p p' : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x c g f u) (d' : StepData x c g f' u')
      {v w : ℋ Profile} (hv : K.Rapid (0.051 - Ep.a) p v)
      (hw : K.Rapid (0.051 - Ep.a) p' w)
      {τ : RefTime} (he : τ.Agrees Ep.lfView f f')
      (hi : τ.has (Ep.mark (i + g.shift (g.recipe.row k).out)))
      (hu : ∀ b : ℋ Addr, Ev (b ∈ g.ins) → Ev (b ≠ a) →
        K.TrSimilar (u b) (u' b))
      (h : K.Similar v w) :
    K.Similar (g.pricedRelay f i k a n u v)
      (g.pricedRelay f' (i + τ.epochs) k a n u' w)

  plot {m : PlotKind} {x c p : ℝ} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
      (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
      {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid (0.051 - Ep.a) p (v t))
      (hf : Ep.lfView.Plot m f)
      (hu : ∀ b : ℋ Addr, Ev (b ∈ g.ins) → Ev (b ≠ a) →
        K.TrPlots m (fun t => u t b))
      (h : K.Plots m v) :
    K.Plots m (fun t => g.pricedRelay (f t) i k a n (u t) (v t))

/-- Priced step estimates at wired outputs. -/
class Pricing : Prop where
  step {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ)
      {b : ℋ Addr} (hb : Ev (b ∈ g.links)) :
    StepRule g i b

  relay {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ)
      {k a : ℋ Addr} (hl : RelayLink g k a) {n : ℋ ℤ} (hn : Ep.Tone n) :
    RelayRule g i k a n

  gain {g : ℋ Gate} (hg : OnBoard g)
      {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hl : Ev ((g.recipe.row k).out ∈ g.links)) :
    K.Bd (rowSlack + 1) (g.gain k)

/-! ## Arbitrary output prices (e.g. printing) -/

namespace Gate
variable [Cur]

/-- Step priced at any output label. -/
@[expose]
def expLetter (g : Gate) (q : ℝ) (f : LF) (i : ℤ) (u : Feed) (a : Addr) : HTrace :=
  K.val ^ q • Ep.step f g i (g.unprice u) a

/-- Like `gain`, at output price q. -/
@[expose]
def expGain (g : Gate) (q : ℝ) (k : Addr) : ℝ :=
  K.val ^ (1 - Ep.a + q + Ep.delay (g.shift (g.recipe.row k).out) - g.rowInputs k)

/-- Like `bareSum`, at output price q. -/
@[expose]
def expSum (g : Gate) (q : ℝ) (f : LF) (i : ℤ) (u : Feed) (a : Addr) : HTrace :=
  fun n => ∑ k ∈ g.rowsFor a,
    g.expGain q k • g.rawBare f i k n ((g.recipe.row k).read n u)

end Gate

/-- Acceptable receipt price (like that of a wired output). -/
structure Quoted (g : ℋ Gate) (b : ℋ Addr) (q : ℋ ℝ) : Prop where
  slot : Ev (b ∈ g.outs)
  range : Ev (Ep.b ≤ q ∧ q ≤ Ep.s ^ 2)
  rows : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = b →
    q + Ep.delay (g.shift b) ≤ g.rowInputs k + rowSlack)

/-- As `StepRule`, but in the case of an arbitrary output price.
(The statements are intentionally parallel, so each has simple normal
forms. In Circuit.Pricing we prove ExportRule, then specialize to links.) -/
structure ExportRule (g : ℋ Gate) (i : ℋ ℤ) (b : ℋ Addr) (q : ℋ ℝ) : Prop where
  safe {x c : ℝ} {f : ℋ LF} {u : ℋ Feed}
      (d : StepData x c g f u) (hx : WorkCap x) (hc : c ≤ -rowSlack) :
    Ep.Safe (x - Ep.a) (8 * c) (g.expLetter q f i u b)

  real {x c : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrReal (u a)) :
    K.TrReal (g.expLetter q f i u b)

  sync {x c : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x c g f u) (d' : StepData x c g f' u')
      {τ : RefTime} (he : τ.Agrees (Ep.rootView (.gate g.addr) i) f f')
      (hi : τ.has (Ep.mark (i + g.shift b)))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrSimilar (u a) (u' a)) :
    K.TrSimilar (g.expLetter q f i u b) (g.expLetter q f' (i + τ.epochs) u' b)

  plot {m : PlotKind} {x c : ℝ} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
      (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
      (hf : Ep.lfView.Plot m f)
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrPlots m (fun t => u t a)) :
    K.TrPlots m (fun t => g.expLetter q (f t) i (u t) b)

  lip {x c z : ℝ} {f f' : ℋ LF} {u u' : ℋ Feed}
      (d : StepData x c g f u) (d' : StepData x c g f' u')
      (hf : Ep.lfView.Bd (-z) (f - f'))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrPays z (u a - u' a)) :
    K.TrPays (z - stepLoss) (g.expLetter q f i u b - g.expLetter q f' i u' b)

  bare {x c : ℝ} {f : ℋ LF} {u : ℋ Feed} (d : StepData x c g f u)
      {p : ℝ} (hi : Ev (∀ a ∈ g.ins, p ≤ (g.consumes a).price))
      (ho : Ev (p ≤ q))
      {n : ℋ ℤ} (hn : Ep.Tone n) :
    K.Pays (p - stepLoss) (g.expLetter q f i u b n - g.expSum q f i u b n)

/-- Like non-relay part of `Pricing`, allowing even a nonwired slot. -/
class ExportPricing : Prop where
  rule {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ)
      {b : ℋ Addr} {q : ℋ ℝ} (hq : Quoted g b q) :
    ExportRule g i b q

  gain {g : ℋ Gate} (hg : OnBoard g)
      {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      {b : ℋ Addr} {q : ℋ ℝ} (hq : Quoted g b q) (he : Ev ((g.recipe.row k).out = b)) :
    K.Bd (rowSlack + 1) (g.expGain q k)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
