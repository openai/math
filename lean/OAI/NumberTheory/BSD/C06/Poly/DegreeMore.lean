module

public import OAI.NumberTheory.BSD.C06.Poly.Degree
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.BLex.Width
import OAI.NumberTheory.BSD.C06.Poly.EulerMore

/-!
# Formulas for rank and degree Euler polynomials
-/

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter
namespace OAI.NumberTheory.BSD.BLex

open EP
variable {E : Geo} {s : Scope} {A : AC}
variable {F G H : BLex (widthChart E s) A}
variable {W : Width} {P : Poly}

theorem rankEuler_eq (hp : P.On s) (h : ∀ᶠ V in tail s, (F.eval V).rank = P V) :
    F.rankEuler = P :=
  LexMod.volEuler_eq hp h

theorem degreeEuler_eq (hp : P.On s) (h : ∀ᶠ V in tail s, (F.eval V).mass = P V) :
    F.degreeEuler = P :=
  LexMod.euler_eq hp h

variable [EulerAPI]

section
variable (F)

theorem rankEuler_eval (h : F.Good W) : F.rankEuler W = (F.eval W).rank :=
  F.gen.volEuler_eval h.gen

theorem degreeEuler_eval (h : F.Good W) : F.degreeEuler W = (F.eval W).mass :=
  F.over.euler_eval .degree h.over

theorem rankEuler_rawEval (h : F.Good W) : F.rankEuler W = (F.rawEval W).rank :=
  F.gen.volEuler_rawEval h.gen

theorem degreeEuler_rawEval (h : F.Good W) : F.degreeEuler W = (F.rawEval W).mass :=
  F.over.euler_rawEval .degree h.over

theorem rankEuler_nonneg (h : F.Good W) : F.rankEuler.Nonneg W :=
  F.gen.volEuler_nonneg h.gen

end

theorem HasGood.eventually_good (h : F.HasGood) : ∀ᶠ V in tail s, F.Good V :=
  h.over.eventually_good

theorem HasGood.eventually_rankEuler (h : F.HasGood) :
    ∀ᶠ V in tail s, F.rankEuler V = (F.eval V).rank :=
  h.gen.eventually_volEuler

theorem HasGood.eventually_degreeEuler (h : F.HasGood) :
    ∀ᶠ V in tail s, F.degreeEuler V = (F.eval V).mass :=
  h.over.eventually_euler .degree

theorem GoodPD.rankEuler_nonneg (h : F.GoodPD) (ad : AllDiv s) : F.rankEuler.Nonneg 0 :=
  h.gen.volEuler_nonneg ad

theorem Exact.rankEuler_apply (h : F.Exact) (W : Width) :
    F.rankEuler W = (F.eval 0).rank :=
  h.gen.volEuler_apply W

theorem Exact.rankEuler_poly (h : F.Exact) :
    F.rankEuler = (F.eval 0).rank • (1 : Poly) :=
  h.gen.volEuler

theorem rankEuler_short {f : F.Hom G} {g : G.Hom H}
    (hF : F.HasGood) (hH : H.HasGood)
    (h : ∀ᶠ V in tail s, (f.eval V).obj.Short (g.eval V).obj) :
    G.rankEuler = F.rankEuler + H.rankEuler := by
  rw [rankEuler_over, rankEuler_over, rankEuler_over]
  exact LexMod.volEuler_short (f := f.over) (g := g.over) hF.over hH.over h

theorem degreeEuler_short {f : F.Hom G} {g : G.Hom H}
    (hF : F.HasGood) (hH : H.HasGood)
    (h : ∀ᶠ V in tail s, (f.eval V).obj.Short (g.eval V).obj) :
    G.degreeEuler = F.degreeEuler + H.degreeEuler :=
  LexMod.euler_short .degree (f := f.over) (g := g.over) hF.over hH.over h

variable [AG.stage.GradeAPI]

theorem rankEuler_base (h : F.Good 0) : F.rankEuler 0 = F.base.rank :=
  LexMod.volEuler_base h.gen

theorem degreeEuler_base (h : F.Good 0) : F.degreeEuler 0 = F.base.mass :=
  LexMod.euler_base .degree h.over

theorem Exact.rankEuler_base (h : F.Exact) (W : Width) :
    F.rankEuler W = F.base.rank :=
  h.gen.volEuler_base W

end OAI.NumberTheory.BSD.BLex
