module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Coefficient sup norm for polynomials

Open `OAI.NumberTheory.Langlands.Euler.CoeffNorm` scoped to enable norm/topology instances for
univariate
and multivariate polynomials. Most useful on degree-bounded pieces. Beware,
without degree bounds multiplication and evaluation need not be continuous!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

variable {σ k : Type*} [NormedField k]

namespace CoeffNorm

/-- Sup norm induced by separating linear functionals. -/
def induced {ι E : Type*} [Nonempty ι] [AddCommGroup E] [Module k E]
    (f : ι → E →ₗ[k] k) (hb : ∀ x, BddAbove (Set.range fun i => ‖f i x‖))
    (h : ∀ x, (∀ i, f i x = 0) → x = 0) : AddGroupNorm E where
  toFun x := ⨆ i, ‖f i x‖
  map_zero' := by simp
  neg' := by simp
  add_le' x y := ciSup_le fun i => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  eq_zero_of_map_eq_zero' x hx := h x fun i =>
    norm_le_zero_iff.mp ((le_ciSup (hb x) i).trans_eq hx)

lemma bdd_of_support {ι : Type*} (f : ι → k) (s : Finset ι) (hf : ∀ i ∉ s, f i = 0) :
    BddAbove (Set.range fun i => ‖f i‖) := by
  apply (((s.finite_toSet.image (fun i => ‖f i‖)).insert 0).subset _).bddAbove
  rintro _ ⟨i, rfl⟩
  by_cases h : i ∈ s
  · exact .inr ⟨i, h, rfl⟩
  · exact .inl (by simp only [hf i h, norm_zero])

end CoeffNorm

open scoped CoeffNorm

section
open Polynomial

namespace CoeffNorm

lemma bdd_poly (p : Polynomial k) : BddAbove (Set.range fun i => ‖p.coeff i‖) :=
  bdd_of_support _ p.support (by simp [mem_support_iff])

scoped instance : NormedAddCommGroup (Polynomial k) :=
  fast_instance% (induced (lcoeff k) bdd_poly (by
    intro p h
    ext i
    simpa [lcoeff_apply] using h i)).toNormedAddCommGroup

end CoeffNorm

lemma norm_le_iff_poly {p : Polynomial k} {r : ℝ} :
    ‖p‖ ≤ r ↔ ∀ i, ‖p.coeff i‖ ≤ r :=
  ciSup_le_iff (CoeffNorm.bdd_poly p)

lemma norm_coeff_le_poly (p : Polynomial k) (i : ℕ) :
    ‖p.coeff i‖ ≤ ‖p‖ :=
  norm_le_iff_poly.mp le_rfl i

namespace CoeffNorm

scoped instance {K : Type*} [NormedField K] [NormedSpace K k] :
    NormedSpace K (Polynomial k) where
  norm_smul_le a p := norm_le_iff_poly.mpr fun i => by
    rw [coeff_smul]
    exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coeff_le_poly p i) (norm_nonneg a))

end CoeffNorm
end

section
open MvPolynomial

namespace CoeffNorm

lemma bdd (p : MvPolynomial σ k) : BddAbove (Set.range fun i => ‖p.coeff i‖) :=
  bdd_of_support _ p.support (by simp [mem_support_iff])

scoped instance : NormedAddCommGroup (MvPolynomial σ k) :=
  fast_instance% (induced (lcoeff k) bdd (by
    intro p h
    ext i
    simpa [lcoeff_apply] using h i)).toNormedAddCommGroup

end CoeffNorm

lemma norm_le_iff {p : MvPolynomial σ k} {r : ℝ} :
    ‖p‖ ≤ r ↔ ∀ i, ‖p.coeff i‖ ≤ r :=
  ciSup_le_iff (CoeffNorm.bdd p)

lemma norm_coeff_le (p : MvPolynomial σ k) (i : σ →₀ ℕ) :
    ‖p.coeff i‖ ≤ ‖p‖ :=
  norm_le_iff.mp le_rfl i

namespace CoeffNorm

scoped instance {K : Type*} [NormedField K] [NormedSpace K k] :
    NormedSpace K (MvPolynomial σ k) where
  norm_smul_le a p := norm_le_iff.mpr fun i => by
    rw [coeff_smul]
    exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coeff_le p i) (norm_nonneg a))

end CoeffNorm
end


end OAI.NumberTheory.Langlands.Euler
