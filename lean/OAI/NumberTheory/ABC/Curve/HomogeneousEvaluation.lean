module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Evaluation of homogeneous polynomials after scaling -/

public section

namespace OAI.NumberTheory.ABC.Curve

open MvPolynomial

variable {σ k : Type*} [Field k]
variable {f : MvPolynomial σ k} {d : ℕ}

lemma eval_smul (hf : f.IsHomogeneous d) (c : k) (P : σ → k) :
    eval (c • P) f = c ^ d * eval P f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hm', Finsupp.degree_apply]
  exact mul_left_comm ..

variable {σ K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
variable {f : MvPolynomial σ K} {d : ℕ}

lemma aeval_smul (hf : f.IsHomogeneous d) (c : L) (P : σ → L) :
    aeval (c • P) f = c ^ d * aeval P f := by
  simpa only [eval_map, aeval_def] using eval_smul (hf.map (algebraMap K L)) c P

end OAI.NumberTheory.ABC.Curve
