module

public import OAI.Analysis.Langlands.Frobenius
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Matrix integrals with the Frobenius norm
-/

public section

open scoped OAI.Analysis.Langlands.Frobenius
open Matrix MeasureTheory

namespace OAI.Analysis.Langlands

variable {α m n p 𝕜 : Type*} [MeasurableSpace α] [Fintype m] [Fintype n] [Fintype p]
  [RCLike 𝕜] {μ : Measure α} {f : α → Matrix m n 𝕜}

lemma integrable_matrix_entry (h : Integrable f μ) (i : m) (j : n) :
    Integrable (fun x => f x i j) μ :=
  (entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.integrable_comp h

lemma integral_matrix_entry (h : Integrable f μ) (i : m) (j : n) :
    (∫ x, f x i j ∂μ) = (∫ x, f x ∂μ) i j :=
  (entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.integral_comp_comm h

lemma integrable_matrix_trace {f : α → Matrix m m 𝕜} (h : Integrable f μ) :
    Integrable (fun x => trace (f x)) μ :=
  (traceLinearMap m 𝕜 𝕜).toContinuousLinearMap.integrable_comp h

lemma integral_matrix_trace {f : α → Matrix m m 𝕜} (h : Integrable f μ) :
    (∫ x, trace (f x) ∂μ) = trace (∫ x, f x ∂μ) :=
  (traceLinearMap m 𝕜 𝕜).toContinuousLinearMap.integral_comp_comm h

lemma integrable_matrix_mul_left (h : Integrable f μ) (B : Matrix p m 𝕜) :
    Integrable (fun x => B * f x) μ :=
  (mulLeftLinearMap n 𝕜 B).toContinuousLinearMap.integrable_comp h

lemma integral_matrix_mul_left (h : Integrable f μ) (B : Matrix p m 𝕜) :
    (∫ x, B * f x ∂μ) = B * (∫ x, f x ∂μ) :=
  (mulLeftLinearMap n 𝕜 B).toContinuousLinearMap.integral_comp_comm h

lemma integrable_matrix_mul_right (h : Integrable f μ) (B : Matrix n p 𝕜) :
    Integrable (fun x => f x * B) μ :=
  (mulRightLinearMap m 𝕜 B).toContinuousLinearMap.integrable_comp h

lemma integral_matrix_mul_right (h : Integrable f μ) (B : Matrix n p 𝕜) :
    (∫ x, f x * B ∂μ) = (∫ x, f x ∂μ) * B :=
  (mulRightLinearMap m 𝕜 B).toContinuousLinearMap.integral_comp_comm h

end OAI.Analysis.Langlands
