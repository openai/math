module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Koszul
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Upper.Recover
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# The complex satisfies RR
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open CategoryTheory.Langlands

private theorem finite_eq {C : Ac} [Abel C] {ℓ : Length C ℝ≥0∞}
    (h : ℓ.Faithful) {X : C} {S T : Sb X} (he : S ≤ T)
    (hl : ℓ.sb S = ℓ.sb T) (hf : ℓ.sb T ≠ ∞) : S = T := by
  refine he.antisymm (h.eGap_eq_zero.mp ((ENNReal.add_left_inj hf).mp ?_))
  have e := ℓ.eGap_add_sb T S
  rw [zero_add]
  rwa [inf_eq_right.mpr he,hl] at e

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d) [R.Coherent] [k.Ready]
    {w : ℝ}

private theorem positive (hw : 0 < w) (A) :
    ExactA (s.lift hw A) (Arrow.d (s.gamma w (i A))) ∧
    s.cohom.err (i A) w = 0 := by
  have c : R.capacity w (i A) = R.chi w (i A) :=
    (R.capacity_le ((k.neutral A).chi_sb_le hw.le)).antisymm (R.chi_le_capacity ..)
  let S := (s.lift hw A).range
  let T := (Arrow.d (s.gamma w (i A))).ker
  have le : S ≤ T := Mor.range_le_ker_iff.mpr (s.lift_d hw A)
  have hS : (length H).sb S = ENNReal.ofReal (R.capacity w (i A)) := by
    change (length H).rk _ = _
    rw [Length.rk_monic _ (s.lift_monic hw A),length_inc,c,(k.neutral A).chi,
      len_tObj,k.width,k.rank]

  have hT : length H (s.cohom.H0 w (i A)) = ENNReal.ofReal (R.capacity w (i A)) :=
    (s.upper.h0 ..).antisymm (hS.ge.trans ((length H).sb_mono le))
  refine ⟨ExactA.iff_range.mpr (finite_eq (faithful H) le (hS.trans hT.symm)
    (s.upper.finite w (i A)).1), ?_⟩
  have h₁ := s.upper.h1 w (i A)
  rw [c, sub_self, ENNReal.ofReal_zero] at h₁
  rw [err_def,h₁.antisymm zero_le,hT,ENNReal.toReal_ofReal (R.capacity_nonneg ..),
    c,ENNReal.toReal_zero,sub_zero,sub_self]

theorem good : s.cohom.Good Set.univ :=
  s.good_of_exact fun {_} hw A => (s.positive hw A).1

theorem rr : s.cohom.RR :=
  s.upper.recover s.exact (s.koszul d.ne) k.dense fun A =>
    tendsto_const_nhds.congr' (
      (eventually_gt_atTop 0).mono fun _ hw => (s.positive hw A).2.symm)
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
