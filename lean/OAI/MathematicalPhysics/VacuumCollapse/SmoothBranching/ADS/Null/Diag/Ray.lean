module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Trace

/-!
# Estimates on one and two rays

Compare ADS Xray.

Estimates with payment by the credit of each net:

* Cost of emitting a response.
* `probe`: bound for testing a player against a ray source
  (**combined** current and response).
* `pairB`, `pairC`: two-ray bounds.
* Improvements when the frequency times the shell scale
  is sufficiently large, e.g. a dispersion gain.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
noncomputable section

open Ultra Micro RM Years Action Front MeasureTheory WGeo
open scoped Real

/-- Stronger credit using an L² derivative. -/
def Strand.expense (w : Strand) (e : Event) : ℝ :=
  lpNorm w.weight 2 volume / √e.tile.R +
    √e.tile.R * lpNorm (deriv w.weight) 2 volume

variable [Request] [Design] [Scene] [Pace] [Mosaic]

/-- Played event with some headroom. -/
structure Ready [Span] (i : HPane) (e : Hy Event) : Prop extends Playing i e where
  gap : e.k * N ^ (0.25 : ℝ) ≲[faint] P (mark i)

/-- Base radius for the dispersion test. -/
def BaseRadius [Span] (i : HPane) (e : Hy Event) : Prop :=
  (e.tile.R * P (mark i) ≲[faint] N) ∨ Ev (0.08 * e.tile.R ≤ Leak.width e.center)

def Spacious (e : Hy Event) : Prop :=
  N ^ (zed / 1000) ≲[faint] e.k * e.tile.R

def LargeTile (e : Hy Event) : Prop :=
  N ^ (1.5 * thicken) ≲[faint] e.k * e.tile.R

/-- Estimate with an improvement in selected cases. -/
structure Payoff (x p : Hy ℝ) (improved : Prop) : Prop where
  cost : x ≲[faint] p
  gain : improved → x ≲[faint] p * N ^ (-1000 * nullGain)

variable [Yard]

structure Paid (e : Hy Event) (n : Hy Net) (p : Hy ℝ) : Prop where
  good : Ev (n.Good e (Ray.flow Yard.dome))
  credit : n.credit e ≲[faint] p

variable [Kit] [Stage] [TieSym] [RakeData] [RawKit]

structure EmitCost [Span] (e : Hy Event) (n : Hy Net) (p : Hy ℝ) : Prop where
  volume : wnorm 1 (emit e n) ≲[faint] p * √(e.k * e.tile.R)
  slice (t : Hy ℝ) : wnorm 1 (atTime (emit e n) t) ≲[faint] p * √e.k
  point (x : Hy ESU) : ‖toFn (emit e n) x‖ ≲[faint] p * e.k ^ 2

class RayAPI : Prop where
  base_radius [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Playing i e)
      (h : LargeTile e) : BaseRadius i e

  emission [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Ready i e)
      {n : Hy Net} {p : Hy ℝ} (h : Paid e n p) :
    EmitCost e n p
  force [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Ready i e)
      {n : Hy Net} {p : Hy ℝ} (h : Paid e n p)
      {F : Hy RawField} (hF : GoodForce F) :
    Payoff ‖cbra (emit e n) F‖ (p * m) (Spacious e)

  solo [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Ready i e)
      {n : Hy Net} {p : Hy ℝ} (h : Paid e n p)
      {j : HPane} {x : Hy RunField} (hx : Player j x) :
    ‖crossA e n (injectPair x)‖ ≲[faint] p
  probe [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Ready i e)
      {n : Hy Net} {p : Hy ℝ} (h : Paid e n p)
      {x : Hy RunField} (hx : Player i x) :
    Payoff ‖crossA e n (injectPair x)‖ p
      ((BaseRadius i e ∧ Spacious e ∧ Spread e n p) ∨
        (LargeTile e ∧ Lively i x))
  smooth [Span] [GoodSpan] {i : HPane} {e : Hy Event} (he : Ready i e)
      (hs : Spacious e) (far : Ev (0.1 ≤ |ESU.z e.center|))
      {w : Hy Strand} (hw : Ev (w.Good e (Ray.flow Yard.dome)))
      {x : Hy RunField} (hx : Player i x) :
    ‖crossA e [w] (injectPair x)‖ ≲[faint] w.expense e * N ^ (-1000 * nullGain)

  pairB [Span] [GoodSpan] {i : HPane} {e f : Hy Event} (he : Ready i e) (hf : Ready i f)
      (hm : Ev (MaskB e f))
      {n n' : Hy Net} {p p' : Hy ℝ} (h : Paid e n p) (h' : Paid f n' p') :
    Payoff ‖crossB e n f n'‖ (p * p')
      ((LargeTile e ∨ LargeTile f) ∧ (Spread e n p ∨ Spread f n' p'))
  pairC [Span] [GoodSpan] {i : HPane} {e f : Hy Event} (he : Ready i e) (hf : Ready i f)
      (hm : Ev (MaskC e f))
      {n n' : Hy Net} {p p' : Hy ℝ} (h : Paid e n p) (h' : Paid f n' p') :
    Payoff ‖crossC e n f n'‖ (p * p')
      ((LargeTile e ∨ LargeTile f) ∧ (Spread e n p ∨ Spread f n' p'))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
