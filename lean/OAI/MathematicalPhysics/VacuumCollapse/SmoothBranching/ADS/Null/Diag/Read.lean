module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIScore

/-!
# Diagonal estimates

We work in a range for ray estimates (`Fine`): it ensures sufficient
separation of exchange and high scales. See ADS Xray.

For A, B and C interactions (see `blockA` etc.) in an appropriate
range, we ask for:

* Interactions kept: an approximation by their principal terms
* Otherwise: a bound; also a gain if the inputs have a soft or
  dispersed slot.

Here vertices are trimmed through the wall. We also ask for the
size estimate on corrections, and for the approximation of the
source term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front MeasureTheory

variable [Request] [Design]

/-- Scale separation for a ray estimate at an event. -/
def Fine [Moment] (e : Event) : Prop :=
  e.k * e.tile.R ≤ N ^ (2 * dFlat) ∨
  (N ^ (Bcore - 1) ≤ e.tile.G * e.tile.R ∧ e.k * e.tile.R ≤ N ^ (2 * Cedge))

variable [Scene]

structure Capture (raw main : Hy ℂ) (price : Hy ℝ) (keep gain : Prop) : Prop where
  kept (h : keep) : ‖raw - main‖ ≲[faint] price * N ^ (-10 * nullGain)
  bound (h : ¬keep) : ‖raw‖ ≲[faint] price
  cheap (h : ¬keep) (hg : gain) : ‖raw‖ ≲[faint] price * N ^ (-10 * nullGain)

variable [Kit] [Stage] [RawKit] [TieSym] [Pace] [Mosaic]

structure Readable [Span] (i : HPane) (e : Hy Event) (p q : Hy ℝ) : Prop
    extends Playing i e where
  fine : Ev (Fine e)
  bands : Ev (p ∈ allBands ∧ q ∈ allBands)

class ReadAPI [RakeData] : Prop where
  token [Span] [GoodSpan] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (he : Readable i e p q) {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    TokenBound (k := e.k) (e.token (P (mark i)) p q x y)

  a [Span] [GoodSpan] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (he : Readable i e p q) (ha : Ev (e.tile.Active e.k)) (ho : Ev (e.k ≤ min p q))
      {x y z : Hy RunField} (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) :
    Capture (blockA e p q true x y z) (traceA e p q x y z)
      (P (mark i)) (Ev (Keep e p q)) (Lively i x ∨ Lively i y ∨ Lively i z)

  b [Span] [GoodSpan] {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
      (he : Readable i e p q) (hf : Readable i f r s)
      (hm : Ev (MaskB e f)) (ho : Ev (e.k ≤ min p q))
      {x y z t : Hy RunField}
      (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) :
    Capture (blockB e p q f r s true x y z t) (traceB e p q f r s x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f r s))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t)

  c [Span] [GoodSpan] {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
      (he : Readable i e p q) (hf : Readable i f r s) (hm : Ev (MaskC e f))
      {x y z t : Hy RunField}
      (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) :
    Capture (blockC e p q f r s x y z t) (traceC e p q f r s x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f r s))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t)

  force [Span] [GoodSpan] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (he : Readable i e p q) {F : Hy RawField} (hF : GoodForce F)
      {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    Capture (cbra (e.correction p q x y) F) (traceF e p q F x y)
      (P (mark i) * m) (Ev (Keep e p q)) True

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
