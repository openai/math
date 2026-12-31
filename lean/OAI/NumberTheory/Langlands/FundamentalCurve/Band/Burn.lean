module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShadowVAdd

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Exhausting the trace kills

Same counting mechanism as in `../Tower/Active/Diagonal/FreshTrace`.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open CategoryTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory TimeGroup
open scoped Ac

variable {R : Arith}
    (A : R.Bundle) (p : Sb A.obj)

/-- Ideal annihilation criterion. -/
public theorem burn {I : R.UnitForm} (hi : I ≤ 0) :
    p.quot ◁ₐ (R.unit.shadow I).incl = 0 ↔
    A.shadow (I +ᵥ A.form) ≤ p := by
  rw [A.shadow_vadd_self hi]
  change _ ↔ (tRUnit _).hom.push (A.obj ◁ₐ (R.unit.shadow I).incl).range ≤ p
  conv_rhs => rhs; rw [← p.ker_proj]
  rw [← Mor.range_seq,Mor.range_le_ker_iff,Mor.seq_assoc, ← tRUnit_nat,
    ← Mor.seq_assoc]
  have r : A.obj ◁ₐ (R.unit.shadow I).incl ≫ₐ p.proj ▷ₐ Tensor.tUnit =
      p.proj ▷ₐ _ ≫ₐ p.quot ◁ₐ (R.unit.shadow I).incl :=
    (wl_seq_wr ..).trans (wr_seq_wl ..).symm
  rw [r]
  constructor
  · intro h
    rw [h,Mor.seq_zero,Mor.zero_seq]
  · intro h
    have e : (p.proj ▷ₐ (R.unit.shadow I).obj).Epic := (R.rightExact_right _).map_epic p.proj_epic
    refine e.cancel.mp ((tRUnit p.quot).hom_monic.cancel.mp ?_)
    rw [Mor.seq_zero,Mor.zero_seq]
    exact h

public theorem torsion_test {X Y : R.C} [IsTorsion X] {q : Mor X Y}
    (hq : q.Epic) (h : R.deg Y = R.deg X) : q.Monic := by
  have k := R.deg_exact ⟨q.ker.incl_monic,q.exact_ker,hq⟩
  exact Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero (by linarith))

public theorem exhaust
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    [HaveAddress] (L : Lines G R) (U : Profile.Cell G)
    (ht : R.rk p.quot = 0) {s : ℝ} (hs : 0 ≤ s)
    (f : Profile G)
    (hd : ∫ z in (U : Set _), f z ∂kappa G = R.deg p.quot)
    (e : ∀ hU (ζ : (L.box U hU).Eval), ζ.trace p.quot s = f (L.addr ζ)) :
    p.quot ◁ₐ (R.unit.shadow (L.negative (U.layer s))).incl = 0 := by
  have : IsTorsion p.quot := R.rk_eq_zero.mp ht
  rcases U.size_nonneg.eq_or_lt with hu | hu
  · rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff U.measure_lt_top.ne).mp hu.symm),
      integral_zero_measure] at hd
    have h : IsZeroA p.quot := R.deg_eq_zero.mp hd.symm
    rw [h]
    exact zero_tMap ..
  rw [burn A p (L.negative_le _)]
  let v := L.box U hu
  have g := L.address U hu
  rw [← g.map, integral_map g.continuous.aemeasurable f.measurable.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hu.le, smul_eq_mul] at hd
  simp_rw [← e] at hd
  let Y := v.reduce (-s) 0 p.quot
  have h : v.weight = U.size := L.weight_box ..
  change U.size * (∫ ζ : v.Eval, ζ.len Y ∂v.law) = _ at hd
  rw [v.integral_len (v.isLocal_reduce ..), Place.len, ← h, mul_div_cancel₀ _ v.weight_pos.ne'] at hd
  have m := torsion_test ((v.shiftUnit p.quot).inv_epic.seq (v.proj_epic (-s) 0 _)) hd

  rw [← L.negative_box U hu hs]
  change A.shadow (A.form.shift v _) ≤ p
  rw [← v.range_lower (neg_nonpos.mpr hs)]
  conv_rhs => rw [← p.ker_proj]
  rw [Mor.range_le_ker_iff, ← v.lower_nat]
  have k : v.Killed s Y := by
    simpa [width, hs] using v.killed_reduce (-s) 0 p.quot
  rw [(v.lower_eq_zero hs).mpr (k.of_monic m), Mor.seq_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
