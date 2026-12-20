module

public import OAI.NumberTheory.BSD.C06.LexCut.Euler
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth

/-! Specialization preserves Euler polynomials. -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.BLex
open RankCircuits.EC (Geo)

variable [LexRedAPI] [EP.EulerAPI]
  {A : AC} [A.Tensor] {E : Geo} {s : Scope}
  (F : BLex (widthChart E s) A) (v : A.Point)

theorem volEuler_red (h : F.over.HasGood) : (F.red v).volEuler = F.gen.volEuler :=
  LexMod.volEuler_congr (h.eventually_good.mono fun _ => F.vol_red_eval v)

variable {F v} {X : F.gen.Cut} {Y : (F.red v).Cut} {W : Width}

theorem Specializes.volEuler (h : F.Specializes v X Y W) :
    Y.sub.volEuler = X.sub.volEuler := by
  apply LexMod.volEuler_congr
  filter_upwards [h.good.hasGood.eventually_good, h.good_red.hasGood.eventually_good]
    with V hV hy
  rw [Y.sub_eval_vol, X.sub_eval_vol]
  exact (h.at_width hV hy).len_eq

open AG in
theorem Specializes.volEuler_quot
    [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI] [LexCogenAPI]
    (h : F.Specializes v X Y W) :
    Y.quot.volEuler = X.quot.volEuler := by
  have hF : F.gen.Good W :=
    LexMod.Cut.top_good.mp (F.specializes_top v h.good).good_gen
  rw [Y.volEuler_quot (F.good_red v h.good) h.good_red, X.volEuler_quot hF h.good_gen,
    F.volEuler_red v h.good.hasGood, h.volEuler]

end OAI.NumberTheory.BSD.BLex
