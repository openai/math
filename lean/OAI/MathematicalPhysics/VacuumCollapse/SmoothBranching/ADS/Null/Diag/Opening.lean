module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICritical

/-!
# Opening a pair

Compare ADS Xray on the principal action.

Here we require the scalar potentials to represent the principal
terms: we may open a high pair and instead pair the potential
against the corresponding waves. Both inputs to this pairing
have the mirror symmetry.

Also a locality property of principal terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front MeasureTheory

def fill [Press] [Period] [UIdx] (v : Veil) (x y : RunField) : ℂ :=
  cbra (wavePart y) (v.op (wavePart x))

variable [Request] [Design] [Scene]
variable [Kit] [Stage] [RawKit] [TieSym] [Pace] [Mosaic] [RakeData]

structure Saved (e : Hy Event) (p q : Hy ℝ) : Prop where
  event : Ev (e ∈ events)
  keep : Ev (Keep e p q)

class ExclusionAPI : Prop where
  a [Span] [GoodSpan] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (he : Saved e p q) (h : ¬Playing i e)
      {x y z : Hy RunField} (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) :
    ‖traceA e p q x y z‖ ≺[coarse] 1

  b [Span] [GoodSpan] {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
      (he : Saved e p q) (hf : Saved f r s)
      (hm : Ev (MaskB e f)) (h : ¬(Playing i e ∧ Playing i f))
      {x y z t : Hy RunField}
      (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) :
    ‖traceB e p q f r s x y z t‖ ≺[coarse] 1

  c [Span] [GoodSpan] {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
      (he : Saved e p q) (hf : Saved f r s)
      (hm : Ev (MaskC e f)) (h : ¬(Playing i e ∧ Playing i f))
      {x y z t : Hy RunField}
      (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) :
    ‖traceC e p q f r s x y z t‖ ≺[coarse] 1

  force [Span] [GoodSpan] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (he : Saved e p q) (h : ¬Playing i e) {F : Hy RawField} (hF : GoodForce F)
      {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    ‖traceF e p q F x y‖ ≺[coarse] 1

class OpeningAPI [Press] [Potentials] : Prop where
  soft [Span] {x : Hy RunField} (h : Reflected x) (y z : Hy RunField) :
    Ev (principalA x y z = softTerm y z x)
  mirror [Span] (x y z : Hy RunField) :
    Ev (softTerm y z (reflectRun .wall x) = softTerm y z x)

  linear [Span] [GoodSpan] {i : HPane}
      {x y z : Hy RunField} (hx : Tested i x) (hy : Tested i y) (hz : Tested i z)
      (ry : Reflected y) (rz : Reflected z) :
    ‖fill (linearVeil x) y z - 2 * principalA x y z‖ ≲[faint]
      P (mark i) * N ^ (-10 * nullGain)

  pair [Span] [GoodSpan] {i : HPane} {x y z t : Hy RunField}
      (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t)
      (rz : Reflected z) (rt : Reflected t) :
    ‖fill (pairVeil (wavePart x) (wavePart y)) z t -
      2 * (principalB x y z t + principalB z t x y + principalC x y z t)‖ ≲[faint]
      P (mark i) ^ 2 * N ^ (-10 * nullGain)

  force [Span] [GoodSpan] {i : HPane} {F : Hy RawField} (hF : GoodForce F)
      {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y)
      (rx : Reflected x) (ry : Reflected y) :
    ‖fill (forceVeil F) x y + 2 * principalF F x y‖ ≲[faint]
      P (mark i) * m * N ^ (-10 * nullGain)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
