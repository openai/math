module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Integral arrow full rank at every point. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac
open FundamentalCurve

variable {R : Arith} (A B : R.Bundle)

structure Fluid (f : Mor A.obj B.obj) : Prop where
  rank : A.rank = B.rank
  arrow (x : Point R) : x.arrow f = x B.obj

variable {f : Mor A.obj B.obj}

theorem fluid_of_quotients (hr : A.rank = B.rank)
    (h : ∀ k, k < B.rank → ∃ (C : R.Bundle) (g : Mor B.obj C.obj),
      (f ≫ₐ g).Epic ∧ k < C.rank) :
    A.Fluid B f where
  rank := hr
  arrow x := by
    refine le_antisymm (x.arrow_le_tgt _) (le_of_not_gt fun lt => ?_)
    rw [x.apply_bundle B.obj, ← B.rank_eq_rk] at lt
    obtain ⟨C, g, he, hc⟩ := h _ lt
    rw [C.rank_eq_rk, ← x.apply_bundle C.obj] at hc
    exact hc.not_ge ((x.read.rk_epic he).symm.trans_le (x.read.rk_seq_le_left f g))

variable {A B}

theorem Fluid.generic (h : A.Fluid B f) : (R.η.map f).IsIso := by
  let P := PointFunctor.generic R
  have r : P.point A.obj = P.point B.obj := by
    rw [P.point.apply_bundle, P.point.apply_bundle, ← rank_eq_rk, ← rank_eq_rk, h.rank]
  have e := h.arrow P.point
  exact ((P.monic_iff f).mpr (e.trans r.symm)).isIso ((P.epic_iff f).mpr e)


theorem Fluid.iso (h : A.Fluid B f) : (A.map B f).IsIso :=
  A.iso.inv_isIso.seq (h.generic.seq B.iso.hom_isIso)

theorem Fluid.strict (h : A.Fluid B f) : A.StrictIso B h.iso.iso := by
  refine Strict.strictIso (A.strict_map B f) fun x => ?_
  change A.obsRank B x (A.map B f) = B.rank
  rw [obsRank, im_map, B.rank_eq_rk, ← x.apply_bundle B.obj]
  exact h.arrow x

