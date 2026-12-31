module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OrderInequality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Crackle: slot test with a spectator denominator
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac
variable {R : Arith} {ι : Type*} {v : ι → R.Place}

private theorem len_sp_ker {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
    (A B : R.Bundle) (f : Mor A.obj B.obj) (X : A.Cut) :
    v.weight * v.len ((((v.reduce a b).map f).push (s.sp a b A X))).obj ≤
      gap (s.sp a b A X) (s.sp a b A (A.map B f).ker) := by
  have e := s.push_sp_le a b A B (X := (A.map B f).ker) (Y := ⊥) f (by simp)
  rw [s.sp_bot, Mor.push_le_iff] at e
  refine le_trans ?_ (gap_anti_right e (s.sp a b A X))
  rw [Place.len, mul_div_cancel₀ _ v.weight_pos.ne']
  have eg := R.deg_exchange ((v.reduce a b).map f) (s.sp a b A X) ⊥
  rw [gap]
  rw [sup_bot_eq] at eg
  exact le_sub_iff_add_le.mpr (eg.trans (by simp; rfl)).le

theorem order_ker [R.Coherent] [R.Excess]
    (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ)
    (A B : R.Bundle) (hA : A.Neutral) (f : Mor A.obj B.obj)
    {X : A.Cut} (hx : A.Rational X) (y : ℝ) :
    ((∑ i ∈ t, (v i).weight * width (a i) (b i)) - y) * gap X (A.map B f).ker ≤
    -(A.d X).toReal + B.dPlus y +
      ∑ i ∈ t, gap ((s i).sp (a i) (b i) A X) ((s i).sp (a i) (b i) A (A.map B f).ker) := by
  have e := A.order_cut B h s t a b f hx 0 y
  have r : R.rank ((A.map B f).push X).obj = gap X (A.map B f).ker := by
    simpa [gap] using! (A.map B f).gap_gc X ⊥
  have z := (A.dPlus_le_dAbs 0).trans (A.neutral_iff_dAbs.mp hA).le
  rw [z.antisymm (A.dPlus_nonneg _), zero_mul, sub_zero, zero_sub, zero_sub,
    ← sub_eq_neg_add, r] at e
  exact e.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => len_sp_ker ..))

variable {A : R.Bundle} {U : A.Cut}

theorem Rational.crackle_rank (hx : A.Rational U) : (A.drop U).rank = A.rank - Ranked.rk U := by
  have e := (A.dropGen U).gap_gc ⊤ ⊥
  simp only [Mor.push_top, (A.dropGen_epic U).range, Mor.pull_bot, hx.ker_dropGen,
    gap, inf_eq_right.mpr (le_top), Sb.rk_bot, sub_zero, Sb.rk_top] at e
  exact e

theorem Rational.crackle_dPlus [R.Coherent] (hx : A.Rational U) (hn : A.Neutral) :
    (A.drop U).dPlus 0 = -(A.d U).toReal := by
  have hz : (A.drop U).dNeg 0 = 0 := le_antisymm
    (((A.dNeg_epic (A.drop U) (A.dropProj_epic U) 0).trans
      (A.dNeg_le_dAbs _)).trans (A.neutral_iff_dAbs.mp hn).le)
    (dNeg_nonneg ..)
  rw [dNeg, zero_mul, sub_zero, sub_eq_zero] at hz
  rw [hz, hx.d_eq, EReal.toReal_coe]
  exact (R.deg_quot _).trans ((congrArg (· - _) hn.deg).trans (zero_sub _))

theorem order_box [R.Compatible] [R.Excess] [DeviationAPI]
    (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ)
    (A B : R.Bundle) (hA : A.Neutral) (hB : B.Neutral)
    {P : A.Cut} (hP : A.Rational P) {U : B.Cut} (hu : B.Rational U)
    {X} (hx : (A.tensor B).Rational X) (y : ℝ) :
    ((∑ i ∈ t, (v i).weight * width (a i) (b i)) - y) * gap X (P.boxPlus U) ≤
    -((A.tensor B).d X).toReal +
        (B.rank * (A.drop P).dPlus y + (A.rank - Ranked.rk P) * -(B.d U).toReal) +
      ∑ i ∈ t, gap ((s i).sp (a i) (b i) (A.tensor B) X)
        ((s i).sp (a i) (b i) (A.tensor B) (P.boxPlus U)) := by
  let C := (A.drop P).tensor (B.drop U)
  let f := A.dropProj P ⊗ₐ B.dropProj U
  have e : ((A.tensor B).map C f).ker = P.boxPlus U := by
    rw [← fiber_ker]
    dsimp only [f, dropProj]
    rw [Sb.ker_tensor_proj]
    simpa only [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
      using (hP.isSat.cross hu.isSat).1
  rw [← e]
  refine (order_ker h s t a b (A.tensor B) C (hA.tensor hB) f hx y).trans
    (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have o := dPlus_tensor_le (A.drop P) (B.drop U) y 0
  rw [add_zero, hu.crackle_dPlus hB, hu.crackle_rank, hP.crackle_rank] at o
  exact o.trans (add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_self _ (R.rank_nonneg _)) (dPlus_nonneg ..)) le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
