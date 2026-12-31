module

public import OAI.NumberTheory.Langlands.ConductorBasic
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
import Mathlib.MeasureTheory.Group.Integral

/-!
# Fourier integral and conductor
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AddCharacter

open Set _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable [MeasurableSpace K] [BorelSpace K]
variable {ψ : AddCharacter K} (μ : Measure K) [μ.IsAddHaarMeasure]

theorem fourierWith_support_ordBall (hψ : ψ ≠ 1) {n : ℤ} {f : K → ℂ}
    (hf : ∀ t ∈ ordBall K n, ∀ x, f (t+x) = f x) {y : K}
    (hy : ψ.fourierWith μ f y ≠ 0) :
    y ∈ ordBall K (-ψ.conductor - n) := by
  refine (forall_ordBall_mul hψ y).mp fun t ht ↦ Subtype.ext ?_
  apply mul_right_cancel₀ hy
  rw [fourierWith, Circle.coe_one, one_mul, ← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ t]
  congr 1; funext x
  rw [hf t ht, add_mul, ψ.map_add, Circle.coe_mul, mul_assoc]

theorem fourierWith_ordBall (hψ : ψ ≠ 1) (n : ℤ) (y : K) :
    ψ.fourierWith μ ((ordBall K n : Set K).indicator (fun _ ↦ 1)) y =
      (ordBall K (-ψ.conductor - n) : Set K).indicator
        (fun _ ↦ (μ.real (ordBall K n) : ℂ)) y := by
  by_cases hy : y ∈ ordBall K (-ψ.conductor - n)
  · rw [indicator_of_mem hy, fourierWith]
    calc
      _ = ∫ x, (ordBall K n : Set K).indicator (fun _ ↦ (1:ℂ)) x ∂μ := by
        congr 1
        funext x
        by_cases hx : x ∈ ordBall K n
        · rw [(forall_ordBall_mul hψ y).mpr hy x hx, Circle.coe_one, one_mul]
        · rw [indicator_of_notMem hx, mul_zero]
      _ = _ := by
        rw [integral_indicator (isOpen_ordBall K n).measurableSet, setIntegral_const]
        simp
  rw [indicator_of_notMem hy]
  by_contra h
  refine hy (fourierWith_support_ordBall μ hψ ?_ h)
  classical
  intro t ht x
  exact if_congr ((ordBall K n).add_mem_cancel_left ht) rfl rfl

end OAI.NumberTheory.Langlands.AddCharacter
