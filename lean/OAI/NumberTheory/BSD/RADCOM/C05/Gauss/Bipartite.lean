module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom
import Mathlib.Analysis.Convex.Integral

/-!
# Complete bipartite sampling inequality
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

theorem avg_pow_le {X : Type*} [PseudoMetricSpace X] [Zero X] [MeasurableSpace X]
    {μ : Measure X} [Nice μ] [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) (n : ℕ) :
    avg μ f ^ n ≤ avg μ (fun x ↦ f x ^ n) := by
  rw [avg_eq hf.integrable, avg_eq (hf.pow n).integrable]
  exact (convexOn_pow n).map_integral_le (by fun_prop) isClosed_Ici
    (Eventually.of_forall h) hf.integrable (hf.pow n).integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Std F] [Centered (gauss F)]

theorem gauss_prod_eq_pow {f : E → ℝ} (hf : Pleasant f) (m : ℕ) :
    avg (gauss (Fin m → E)) (fun x ↦ ∏ i, f (x i)) =
      avg (gauss E) f ^ m := by
  rw [avg_eq (Pleasant.integrable (by fun_prop)), avg_eq hf.integrable,
    gauss_pi, integral_fintype_prod_eq_pow, Fintype.card_fin]

private theorem replicate {f : E × F → ℝ} (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) (m : ℕ) :
    avg (gauss (E × F)) f ^ m ≤
      avg (gauss (E × (Fin m → F))) (fun x ↦ ∏ j, f (x.1,x.2 j)) := by
  rw [gauss_fubini hf, gauss_fubini (by fun_prop),
    avg_congr (fun x ↦ gauss_prod_eq_pow (f := fun y ↦ f (x,y)) (by fun_prop) m)]
  exact avg_pow_le (by fun_prop) (fun x ↦ avg_nonneg (by fun_prop) (fun y ↦ h _)) m

private theorem replicate' {f : E × F → ℝ} (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) (m : ℕ) :
    avg (gauss (E × F)) f ^ m ≤
      avg (gauss ((Fin m → E) × F)) (fun x ↦ ∏ i, f (x.1 i,x.2)) := by
  rw [gauss_fubini_symm hf, gauss_fubini_symm (by fun_prop),
    avg_congr (fun y ↦ gauss_prod_eq_pow (f := fun x ↦ f (x,y)) (by fun_prop) m)]
  exact avg_pow_le (by fun_prop) (fun y ↦ avg_nonneg (by fun_prop) (fun x ↦ h _)) m

theorem bipartite {f : E × F → ℝ} (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) (m n : ℕ) :
    avg (gauss (E × F)) f ^ (m*n) ≤
      avg (gauss ((Fin m → E) × (Fin n → F))) (fun x ↦ ∏ i, ∏ j, f (x.1 i,x.2 j)) := by
  rw [Nat.mul_comm,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (avg_nonneg hf h) n) (replicate hf h n) m).trans ?_
  exact replicate' (by fun_prop) (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ h _)) m

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
