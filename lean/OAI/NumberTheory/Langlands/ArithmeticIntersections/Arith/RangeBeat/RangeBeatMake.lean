module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.SbFactor

/-! Beats from box radices -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat
open scoped Ac
open FundamentalCurve

variable {R S : Arith} {m : Map R S} {v : S.Place} {a b : ℝ}
  {A B : R.Bundle} {f : Mor A.obj B.obj}

theorem iso_of_killed (r : A.rank = B.rank) (k : v.Killed b (m.c f.range.quot)) :
    (A.map B f).IsIso := by
  let P := PointFunctor.generic R
  have pr : P.point A.obj = P.point B.obj :=
    A.rank_eq_rk.symm.trans (r.trans B.rank_eq_rk)
  have := k.isLocal.isTorsion
  have e : P.point.arrow f = P.point B.obj := by
    rw [Point.arrow, sub_eq_self]
    exact (m.rank_eq _).symm.trans
      ((S.rank_iso (m.fiber.app _)).symm.trans (IsTorsion.rk_eq _))
  have h : (R.η.map f).IsIso :=
    ((P.monic_iff f).mpr (e.trans pr.symm)).isIso ((P.epic_iff f).mpr e)
  exact A.iso.inv_isIso.seq (h.seq B.iso.hom_isIso)

theorem of_cover (r : A.rank = B.rank)
    {X Y : S.C} [IsBundle X] [IsBundle Y]
    {g : Mor X Y} (hg : (S.η.map g).IsIso)
    (low : v.VanishesTo g a) (high : v.CapturesLoss g b) (hb : 0 ≤ b)
    {p : Mor X (m.c A.obj)} {q : Mor Y (m.c B.obj)} (hp : p.Epic) (hq : q.Epic)
    (sq : g ≫ₐ q = p ≫ₐ m.c.map f) :
    RangeBeat m v a b A B f := by
  obtain ⟨ex, epi⟩ := m.exactC.rightExact f.exact_range f.range.proj_epic
  have k : v.Killed b (m.c f.range.quot) := by
    have z : g ≫ₐ q ≫ₐ m.c.map f.range.proj = 0 := by
      rw [← Mor.seq_assoc, sq, Mor.seq_assoc, ex.seq_eq_zero, Mor.seq_zero]
    have t := g.exact_range.seq_desc g.range.proj_epic _ z
    have e := hq.seq epi
    rw [← t] at e
    exact ((v.capturesLoss_iff hg hb).mp high).of_epic e.of_seq
  refine ⟨iso_of_killed r k, k, fun ha => ?_⟩
  obtain ⟨ex', epi'⟩ := v.reduce_rightExact (-a) 0 ex epi
  have z : (v.reduce (-a) 0).map (m.c.map f) = 0 :=
    low.of_epi hp sq (neg_nonpos.mpr ha.le) (by simp)
  exact (ex'.monic_iff.mpr z).isIso epi'

