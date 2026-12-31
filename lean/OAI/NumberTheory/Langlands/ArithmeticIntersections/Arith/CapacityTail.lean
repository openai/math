module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Tails of capacity
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable (R : Arith) [Coherent R]

theorem tendsto_capacity_sub_chi (X : R.C) :
    Tendsto (fun w => R.capacity w X - R.chi w X) atTop (𝓝 0) := by
  let S := R.tors X
  let A := Bundle.of S.quot
  have h := (A.degree.tendsto_profit_atBot.comp tendsto_neg_atTop_atBot).sub_const A.degree.total
  rw [sub_self] at h
  refine h.congr (fun w => ?_)
  have hr : Ranked.rk (⊤ : A.Cut) = R.rk S.quot := by rw [Sb.rk_top]; rfl
  have hd : A.degree.total = R.deg S.quot := by
    rw [Degree.total, Bundle.degree_apply, A.d_top, EReal.toReal_coe]; rfl
  rw [Function.comp_apply, ← A.capacity_eq_profit, hr, hd, R.capacity_torsion_short w S.short,
    chi, R.deg_exact S.short, R.rk_exact S.short, IsTorsion.rk_eq S.obj]
  change R.capacity w S.quot + _ - _ = _
  ring

theorem tendsto_capacity_atBot (X : R.C) :
    Tendsto (fun w => R.capacity w X) atBot (𝓝 (R.deg (R.tors X).obj)) := by
  let S := R.tors X
  let A := Bundle.of S.quot
  have h := (A.degree.tendsto_profit_atTop.comp tendsto_neg_atBot_atTop).const_add (R.deg S.obj)
  rw [add_zero] at h
  refine h.congr (fun w => ?_)
  rw [Function.comp_apply, ← A.capacity_eq_profit, R.capacity_torsion_short w S.short]
  rfl

theorem tendsto_capacity_atBot_bundle (X : R.C) [IsBundle X] :
    Tendsto (fun w => R.capacity w X) atBot (𝓝 0) := by
  have h := R.tendsto_capacity_atBot X
  rwa [R.deg_eq_zero.mpr R.isZero_bundle_torsion] at h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
