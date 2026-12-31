module

public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomial functions with a degree bound

Evaluating at coordinate functions gives a filtration on functions on X.
The coordinates need not be algebraically independent.
-/

namespace OAI.Algebra

@[expose] public noncomputable section

variable {ι X R : Type*} [CommSemiring R] (x : ι → X → R)

/-- The functions on X represented by polynomials of total degree at most k. -/
def polynomialFunctions (k : ℕ) : Submodule R (X → R) :=
  (MvPolynomial.restrictTotalDegree ι R k).map (MvPolynomial.aeval x).toLinearMap

namespace polynomialFunctions

variable {k l : ℕ} {f g : X → R}

theorem mem_iff : f ∈ polynomialFunctions x k ↔
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ k ∧ MvPolynomial.aeval x p = f := by
  simp only [polynomialFunctions, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
  rfl

theorem mono : Monotone (polynomialFunctions x) := by
  intro i j le f hf
  obtain ⟨p, hp, e⟩ := (mem_iff _).mp hf
  exact (mem_iff _).mpr ⟨p, hp.trans le, e⟩

theorem const_mem (r : R) (k : ℕ) : (fun _ => r) ∈ polynomialFunctions x k :=
  (mem_iff _).mpr ⟨.C r, by simp, by ext; simp⟩

theorem mul_mem {x : ι → X → R} (hf : f ∈ polynomialFunctions x k)
    (hg : g ∈ polynomialFunctions x l) :
    f * g ∈ polynomialFunctions x (k + l) := by
  obtain ⟨p, hp, rfl⟩ := (mem_iff _).mp hf
  obtain ⟨q, hq, rfl⟩ := (mem_iff _).mp hg
  exact (mem_iff _).mpr ⟨p * q, (MvPolynomial.totalDegree_mul ..).trans
    (add_le_add hp hq), map_mul _ _ _⟩

theorem coord_mem [Nontrivial R] (i : ι) : x i ∈ polynomialFunctions x 1 :=
  (mem_iff _).mpr ⟨.X i, by simp, MvPolynomial.aeval_X ..⟩

theorem affine_mem [Nontrivial R] [Fintype ι] (a : ι → R) (u : R) :
    (fun y => (∑ i, a i * x i y) + u) ∈ polynomialFunctions x 1 := by
  have e := (polynomialFunctions x 1).sum_mem (t := Finset.univ)
    (fun i _ => (polynomialFunctions x 1).smul_mem (a i) (coord_mem x i))
  have eq : (fun y => ∑ i, a i * x i y) = ∑ i, a i • x i := by ext; simp
  exact (polynomialFunctions x 1).add_mem (eq.symm ▸ e) (const_mem x u _)

theorem cubic_mem [Nontrivial R] [Fintype ι] (a b c : ι → R) (u v w : R) :
    (fun y => ((∑ i, a i * x i y) + u) * ((∑ i, b i * x i y) + v) *
      ((∑ i, c i * x i y) + w)) ∈ polynomialFunctions x 3 := by
  have h := mul_mem (mul_mem (affine_mem x a u) (affine_mem x b v)) (affine_mem x c w)
  rw [show 1 + 1 + 1 = (3 : ℕ) from rfl] at h
  exact h

end polynomialFunctions

end

end OAI.Algebra
