module

public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI

import OAI.NumberTheory.BSD.C06.LexCut.Good
import OAI.NumberTheory.BSD.C06.Poly.EulerMore

/-! Euler polynomial additivity on short exact sequences. -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness RankCircuits.EC AG

variable [EP.EulerAPI]
  {E : Geo} {s : Scope} {C : Stage} {v : C.Obj → ℝ}
  {F G H : LexMod (widthChart E s) C}
  {p : F.Hom G} {q : G.Hom H}

theorem Short.euler (h : Short p q) (hv : AdditiveInvariant v)
    (hF : F.HasGood) (hH : H.HasGood) :
    G.euler v = F.euler v + H.euler v :=
  euler_short (f := p) (g := q) hv hF hH
    (hF.eventually_good.mono fun _ => h.eval)

theorem Short.volEuler (h : Short p q) (hF : F.HasGood) (hH : H.HasGood) :
    G.volEuler = F.volEuler + H.volEuler :=
  h.euler .vol hF hH

namespace Cut

variable [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI] [LexCogenAPI]
  (X : F.Cut) {W : Width}

theorem euler_quot (hv : AdditiveInvariant v) (hF : F.Good W) (hx : X.Good W) :
    X.quot.euler v = F.euler v - X.sub.euler v := by
  rw [hx.hasQuot.short.euler hv hx.hasGood (quot_good hx hF).hasGood, add_sub_cancel_left]

theorem volEuler_quot (hF : F.Good W) (hx : X.Good W) :
    X.quot.volEuler = F.volEuler - X.sub.volEuler :=
  X.euler_quot .vol hF hx

end Cut
end OAI.NumberTheory.BSD.LexMod
