module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart

/-!
# Homogenize using an existing variable
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open MvPolynomial

variable {I R S : Type*} [CommSemiring R]

/-- Raise components to common degree d using Xᵢ. -/
def homogenize (i : I) (d : ℕ) (p : MvPolynomial I R) : MvPolynomial I R :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), homogeneousComponent n p * X i ^ (d - n)

variable {p : MvPolynomial I R} {d : ℕ}

lemma homog_homogenize (i : I) (hp : p.totalDegree ≤ d) :
    (homogenize i d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro n hn
  have h := (homogeneousComponent_isHomogeneous n p).mul (isHomogeneous_X_pow i (d - n))
  rwa [Nat.add_sub_of_le (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hp)] at h

variable [CommSemiring S] [Algebra R S]

lemma aeval_homogenize {v : I → S} {i : I} (h : v i = 1)
    (d : ℕ) (p : MvPolynomial I R) :
    aeval v (homogenize i d p) = aeval v p := by
  simp only [homogenize,map_sum,map_mul,map_pow,aeval_X,h,one_pow,mul_one]
  rw [← map_sum,sum_homogeneousComponent]

lemma homog_aeval_smul (hp : p.IsHomogeneous d) (a : S) (v : I → S) :
    aeval (a • v) p = a ^ d * aeval v p :=
  _root_.AlgebraicGeometry.PSpace.hom_eval_scale hp (aeval _).toRingHom (aeval _).toRingHom a
    (by simp) (by simp)

end OAI.AlgebraicGeometry.ZilberPink.AG
