module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Tests

/-!
# Packing fixed-support polynomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage
open MvPolynomial (C X mem_support_iff)

variable {μ : Type} {u : Ultrafilter ℕ}

/-- Assemble a polynomial from coefficients at the given exponents. -/
def scroll {ι : Type} (ix : ι → μ →₀ ℕ) (v : ι → K) : Poly μ :=
  ∑ᶠ j, MvPolynomial.monomial (ix j) (v j)

variable {ι : Type} [Finite ι] {ix : ι → μ →₀ ℕ} {v : ι → K}

lemma scroll_coeff (hi : Function.Injective ix) (v : ι → K) (j) :
    (scroll ix v).coeff (ix j) = v j := by
  classical
  let := Fintype.ofFinite ι
  rw [scroll, finsum_eq_sum_of_fintype, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro k _ ne
    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => ne (hi h))]

lemma scroll_off {e} (he : e ∉ Set.range ix) : (scroll ix v).coeff e = 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [scroll, finsum_eq_sum_of_fintype, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun _ _ => by
    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => he ⟨_, h⟩)]

lemma scroll_support : ((scroll ix v).support : Set _) ⊆ Set.range ix :=
  fun _ he => by_contra fun ne => (mem_support_iff.mp he) (scroll_off ne)

lemma scroll_eq (hi : Function.Injective ix) {f : Poly μ}
    (hs : (f.support : Set _) ⊆ Set.range ix) (hv : ∀ j, f.coeff (ix j) = v j) :
    scroll ix v = f := by
  ext e
  by_cases he : e ∈ Set.range ix
  · obtain ⟨j, rfl⟩ := he
    rw [scroll_coeff hi, hv]
  · rw [scroll_off he]
    exact (MvPolynomial.notMem_support_iff.mp (fun h => he (hs h))).symm

lemma scroll_injective (hi : Function.Injective ix) :
    Function.Injective (scroll ix) := by
  intro v w h
  funext j
  rw [← scroll_coeff hi v, ← scroll_coeff hi w, h]

omit [Finite ι] in
lemma scroll_zero (ix : ι → μ →₀ ℕ) : scroll ix 0 = 0 := by simp [scroll]

lemma scroll_add (ix : ι → μ →₀ ℕ) (v w : ι → K) :
    scroll ix (v+w) = scroll ix v + scroll ix w := by
  let := Fintype.ofFinite ι
  simp only [scroll, finsum_eq_sum_of_fintype, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma scroll_sub (ix : ι → μ →₀ ℕ) (v w : ι → K) :
    scroll ix (v-w) = scroll ix v - scroll ix w := by
  rw [eq_sub_iff_add_eq, ← scroll_add, sub_add_cancel]

lemma scroll_C_mul (ix : ι → μ →₀ ℕ) (a : K) (v : ι → K) :
    C a * scroll ix v = scroll ix (fun j => a * v j) := by
  let := Fintype.ofFinite ι
  simp only [scroll, finsum_eq_sum_of_fintype, Finset.mul_sum, MvPolynomial.C_mul_monomial]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
