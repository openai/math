module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint

/-!
# Paint specialization laws

Local formulas including for global heights reading localized scalar
profiles. The realization is stated on actual levels and bounded scores.
Use with `OrdinaryAPI`, `RoomAPI`, `SunAPI`, depending on downstream
application.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- The scalar-divisor response of a global (point) observation with
some pitch `r`. -/
structure ReadsGlobal (d : D) (o : F.Model) (H : F.Model → ℝ) (r : D → ℝ) : Prop
    extends F.IsGlobalHeight d o H where
  add (e f) : r (e+f) = r e + r f
  smul (t : ℝ) (e) : r (t • e) = t * r e
  inf (e f) : r (e ⊓ f) = r e ⊓ r f
  unit : r d = 1
  twist (M : F.Model) (e) : H (twist e M) = H M + r e

/-- Changes and null changes in an ordinary room. -/
structure PaintFacts : Prop where
  pt_twist {d o H} (h : F.IsHeight d o H) {M} (hm : Near d o M) (t : ℝ) :
    (F.ordinary d o H).pt (twist (t • d) M) = shift ((F.ordinary d o H).pt M) t
  pt_paint {d o H} (h : F.IsHeight d o H) {X : Score2 F.Generic} (hx : X.Bounded)
      (ha : ∀ t, F.Actual (X.ge t)) :
    (F.ordinary d o H).pt (o.paint d X) = (F.ordinary d o H).sun X
  charges {d} (hd : 0 ≤ d) (M : F.Model) {X : Score F.Generic} (hx : X.Bounded)
      (ha : ∀ t, F.Actual (X.ge t)) (i) :
    (M.paint d X).charges i = M.charges i + D.deg d i * X.mean
  global_twist {d o H r} (h : F.ReadsGlobal d o H r) (M) (e) :
    (F.totalScope d o H).pt (twist e M) = shift ((F.totalScope d o H).pt M) (r e)
  global_null {d o H r} (h : F.ReadsGlobal d o H r) {e M N} (he : r e = 0)
      (hn : Near e M N) :
    (F.totalScope d o H).pt M = (F.totalScope d o H).pt N
  global_paint {d o H r} (h : F.ReadsGlobal d o H r) {e} (he : 0 ≤ e)
      {X : Score2 F.Generic} (hx : X.Bounded) (ha : ∀ t, F.Actual (X.ge t)) :
    (F.totalScope d o H).pt (o.paint e X) = (F.totalScope d o H).sun (X.scale (r e))

class PaintAPI : Prop where
  pf {D : DivSys} (F : Fam D) [F.Sound] : F.PaintFacts

export PaintAPI (pf)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
