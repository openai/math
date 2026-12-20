module

public import OAI.NumberTheory.BSD.RADCOM.MatrixMeasurable
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace OAI.NumberTheory.BSD.RADCOM.C11

structure GradeLabel (β : ℝ) (S : Finset TBin) (μ : Measure GVal) : Prop where
  prob : IsProbabilityMeasure μ
  g_symm : ∀ᵐ x ∂μ, x.g.IsSymm
  t_symm : ∀ᵐ x ∂μ, x.t.IsSymm
  t_mem : ∀ᵐ x ∂μ, x.t ∈ S
  g_memLp : MemLp GVal.g 2 μ
  mean_g : ∫ x, x.g ∂μ = 0
  mean_t : ∫ x, realM x.t ∂μ = 0
  det : ∫ x, (realM x.t).det ∂μ = 0
  mixed u v : ∫ x, quadM x.g u * quadM (realM x.t) v ∂μ = β⁻¹ * (u ⬝ᵥ v)^2

end OAI.NumberTheory.BSD.RADCOM.C11
