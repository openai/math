module

public import Mathlib.LinearAlgebra.Vandermonde

/-! # Vandermonde interpolation in modules -/

public section

namespace OAI.LinearAlgebra.Langlands

open Matrix

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
  {n : ℕ}

/-- Values of a vector polynomial at distinct scalars determine its coefficients. -/
theorem mem_of_vandermonde {c : Fin n → k} (hc : Function.Injective c)
    (L : Submodule k M) (v : Fin n → M)
    (hv : ∀ j, ∑ i, (c j) ^ i.val • v i ∈ L) (i : Fin n) :
    v i ∈ L := by
  have hx : IsUnit (vandermonde c) :=
    (isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc))
  obtain ⟨x, hx⟩ := (vecMul_surjective_iff_isUnit.mpr hx) (Pi.single i 1)
  have h (b : Fin n) : ∑ j, x j * (c j) ^ b.val = if b = i then 1 else 0 := by
    simpa only [vecMul, dotProduct, vandermonde_apply, Pi.single_apply] using congrFun hx b
  have ha : ∑ j, x j • ∑ b, (c j) ^ b.val • v b ∈ L :=
    L.sum_mem fun j _ => L.smul_mem _ (hv j)
  simp_rw [Finset.smul_sum, ← mul_smul] at ha
  rw [Finset.sum_comm] at ha
  simp_rw [← Finset.sum_smul, h] at ha
  simpa using ha

end OAI.LinearAlgebra.Langlands
