module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Peeking through sums and integrals, assuming absolute convergence
componentwise. No topology instances on matrices required. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace Mask
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Mask ι)
variable {α : Type*}

def coeff (i j : ι) := P.peek (single i j 1)

theorem peek_sum (A : Mat ι) : P.peek A = ∑ i, ∑ j, A i j * P.coeff i j := by
  conv_lhs => rw [A.matrix_eq_sum_single]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff, ← smul_eq_mul, ← map_smul]
  simp

open MeasureTheory

theorem peek_hasSum {A : α → Mat ι} {B : Mat ι}
    (h : ∀ i j, HasSum (fun x => A x i j) (B i j)) :
    HasSum (fun x => P.peek (A x)) (P.peek B) := by
  simp_rw [peek_sum]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => (h i j).mul_right _

theorem peek_hasSum_mul {A : α → Mat ι} {w : α → ℂ} {B : Mat ι}
    (h : ∀ i j, HasSum (fun x => w x * A x i j) (B i j)) :
    HasSum (fun x => w x * P.peek (A x)) (P.peek B) := by
  simpa using P.peek_hasSum (A := fun x => w x • A x) h

theorem peek_summable {A : α → Mat ι}
    (h : ∀ i j, Summable fun x => A x i j) : Summable fun x => P.peek (A x) :=
  (P.peek_hasSum (B := of fun i j => ∑' x, A x i j) (fun i j => (h i j).hasSum)).summable

variable [MeasurableSpace α] {μ : Measure α} {A : α → Mat ι}

theorem peek_integrable (h : ∀ i j, Integrable (fun x => A x i j) μ) :
    Integrable (fun x => P.peek (A x)) μ := by
  simp_rw [peek_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).mul_const _

theorem peek_integral {B : Mat ι} (h : ∀ i j, Integrable (fun x => A x i j) μ)
    (g : ∀ i j, ∫ x, A x i j ∂μ = B i j) :
    ∫ x, P.peek (A x) ∂μ = P.peek B := by
  simp_rw [peek_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const, g]
    · exact fun j _ => (h i j).mul_const _
  · exact fun i _ => integrable_finsetSum _ fun j _ => (h i j).mul_const _

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
