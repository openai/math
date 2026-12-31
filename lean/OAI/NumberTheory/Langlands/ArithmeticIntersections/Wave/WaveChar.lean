module

public import OAI.NumberTheory.Langlands.TimeGroup.Test
public import OAI.NumberTheory.Langlands.CompactUnitary
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Ops

/-!
# Smoothness for separated character tests
-/

public section
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open LieTheory.Langlands

lemma smooth_char {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    (X : URep G) : Smooth X.char := by
  intro g
  have : ContDiff ℝ ω (fun x => ∑ i, X.coeff i i (g * LieAlg.exp x)) :=
    ContDiff.sum (fun i _ => X.contDiff_coeff i i g)
  exact this.of_le le_top

lemma test_char {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (X : URep G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsGroupTest (fun z : TimeGroup G => f z.1.toAdd * X.char z.2) := by
  exact (TimeGroup.isGroupTest_time hf hc).mul_right
    ((smooth_char X).comp_hom (ContinuousMonoidHom.snd (Multiplicative ℝ) G))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
