module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Specialization into a chamber as an observation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : v.Eval)
variable (s : Specialization v) [s.Good] (a b : ℝ)
variable [EvalRank]

theorem redLen_ppSp {A : R.B} (p : R.gen.pp.pred A) :
    e.redLen a b (s.ppSp a b p) = width a b * R.rank (Sb.obj p) :=
  e.len_sp s a b A p

variable [RankQuotients.{0}]

theorem len_atSp {A : R.B} (p : R.gen.pp.pred A) :
    (e.chamber a b).len (e.atSp s a b p) = width a b * R.gen.rankPP.len p :=
  ((e.Q a b).len_app _).trans (e.redLen_ppSp s a b p)

def obs : Obs R.gen.rankPP (e.chamber a b) where
  sp := e.atSp s a b
  sp_bot {_} := by rw [atSp, Specialization.ppSp_bot, RawPP.Hom.app_bot]
  sp_top {_} := by rw [atSp, Specialization.ppSp_top, RawPP.Hom.app_top]
  inc f _ _ h := by
    unfold atSp
    rw [← RawPP.Hom.app_map]
    exact (e.Q a b).toHom.mono ((s.spMap a b).inc f h)
  scale := width a b
  nonneg := le_max_right ..
  len := e.len_atSp s a b

theorem obs_scale : (e.obs s a b).scale = width a b := rfl

theorem obs_sp {A : R.B} (p : R.gen.pp.pred A) :
    (e.obs s a b).sp p = e.atSp s a b p := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
