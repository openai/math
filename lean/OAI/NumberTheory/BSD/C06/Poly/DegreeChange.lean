module

public import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
import OAI.NumberTheory.BSD.C06.Poly.Basic
import OAI.NumberTheory.BSD.C06.Poly.EulerChange

/-!
# More covariance formulas for rank and degree Euler polynomials
-/

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter
namespace OAI.NumberTheory.BSD.BLex
open EP

variable {E : Geo} {s : Scope} {A : AC}

/-! ## Tensor by a fixed bundle -/

section
variable [A.Tensor] {F : BLex (widthChart E s) A} (X : A.Bundle)

variable [EulerAPI]

theorem rankEuler_tensLeft (h : F.HasGood) :
    (F.tensLeft X).rankEuler = X.rank • F.rankEuler := by
  apply rankEuler_eq (F.rankEuler_on.smul _)
  filter_upwards [h.eventually_rankEuler] with W hw
  rw [Poly.smul_apply, hw]
  exact AC.Bundle.rank_tens X (F.eval W)

theorem degreeEuler_tensLeft (h : F.HasGood) :
    (F.tensLeft X).degreeEuler =
      X.mass • F.rankEuler + X.rank • F.degreeEuler := by
  apply degreeEuler_eq ((F.rankEuler_on.smul _).add (F.degreeEuler_on.smul _))
  filter_upwards [h.eventually_rankEuler, h.eventually_degreeEuler] with W hr hd
  rw [Poly.add_apply, Poly.smul_apply, Poly.smul_apply, hr, hd]
  exact AC.Bundle.mass_tens X (F.eval W)

theorem rankEuler_tensRight (h : F.HasGood) :
    (F.tensRight X).rankEuler = X.rank • F.rankEuler :=
  (F.tensBraid X).rankEuler_eq.symm.trans (rankEuler_tensLeft X h)

theorem degreeEuler_tensRight (h : F.HasGood) :
    (F.tensRight X).degreeEuler =
      X.mass • F.rankEuler + X.rank • F.degreeEuler :=
  (F.tensBraid X).degreeEuler_eq.symm.trans (degreeEuler_tensLeft X h)

end

/-! ## Affine change -/

open AG
variable {t : Scope} {c : WidthAffine s t} {F : BLex (widthChart E t) A} {W : Width}
variable [stage.GradeAPI]

section
variable [EulerAPI]

theorem rankEuler_change_of_tail (h : ∀ᶠ V in tail s, F.Good (c.wt V)) :
    (F.change c).rankEuler = EP.pre c.A (EP.shift c.T • F.rankEuler) :=
  LexMod.euler_change_of_tail .vol (h.mono fun _ hv => hv.gen)

theorem HasGood.rankEuler_shift (h : F.HasGood) {T : Width} (ht : GoodWidthIn t T) :
    (F.shift ht).rankEuler = EP.shift T • F.rankEuler :=
  h.gen.euler_shift .vol ht

theorem Exact.rankEuler_change (h : F.Exact) (c : WidthAffine s t) :
    (F.change c).rankEuler = EP.pre c.A (EP.shift c.T • F.rankEuler) :=
  h.gen.euler_change .vol c

theorem degreeEuler_change_of_tail (h : ∀ᶠ V in tail s, F.Good (c.wt V)) :
    (F.change c).degreeEuler = EP.pre c.A (EP.shift c.T • F.degreeEuler) :=
  LexMod.euler_change_of_tail .degree (h.mono fun _ hv => hv.over)

theorem HasGood.degreeEuler_shift (h : F.HasGood) {T : Width} (ht : GoodWidthIn t T) :
    (F.shift ht).degreeEuler = EP.shift T • F.degreeEuler :=
  h.over.euler_shift .degree ht

theorem Exact.degreeEuler_change (h : F.Exact) (c : WidthAffine s t) :
    (F.change c).degreeEuler = EP.pre c.A (EP.shift c.T • F.degreeEuler) :=
  h.over.euler_change .degree c

end

variable [LexSiteAPI] [stage.PDDAPI]

theorem ChangeGood.eventually (h : F.ChangeGood c W) :
    ∀ᶠ V in tail s, F.ChangeGood c V := h.over.eventually

variable [EulerAPI]

theorem ChangeGood.rankEuler (h : F.ChangeGood c W) :
    (F.change c).rankEuler = EP.pre c.A (EP.shift c.T • F.rankEuler) :=
  h.gen.euler .vol

theorem ChangeGood.rankEuler_linear (h : F.ChangeGood c W) (hz : c.T = 0) :
    (F.change c).rankEuler = EP.pre c.A F.rankEuler :=
  h.gen.euler_linear .vol hz

theorem Good.rankEuler_shrink (h : F.Good W) (hst : s ⊆ t) (hw : W.In s) :
    (F.shrink hst).rankEuler = cut s F.rankEuler :=
  h.gen.euler_shrink .vol hst hw

theorem ChangeGood.degreeEuler (h : F.ChangeGood c W) :
    (F.change c).degreeEuler = EP.pre c.A (EP.shift c.T • F.degreeEuler) :=
  h.over.euler .degree

theorem ChangeGood.degreeEuler_linear (h : F.ChangeGood c W) (hz : c.T = 0) :
    (F.change c).degreeEuler = EP.pre c.A F.degreeEuler :=
  h.over.euler_linear .degree hz

theorem Good.degreeEuler_shrink (h : F.Good W) (hst : s ⊆ t) (hw : W.In s) :
    (F.shrink hst).degreeEuler = cut s F.degreeEuler :=
  h.over.euler_shrink .degree hst hw

end OAI.NumberTheory.BSD.BLex
