module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm

/-!
# Unitary helpers for plane tests

Bridge between the row convention used in Stat (`act` = row times matrix)
and `Circular`. `Cov.Fidelity` is just unitarity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Stat
open scoped ComplexConjugate

namespace Cov

variable {I : Type} [Fintype I]

/-- Unitary, tested on rows. -/
def Fidelity (U : I → I → ℂ) : Prop := by
  classical
  exact ∀ i j, ∑ k, U i k * conj (U j k) = if i = j then 1 else 0

namespace Fidelity

variable {U : I → I → ℂ} (h : Fidelity U)
include h

lemma row [DecidableEq I] (i j : I) :
    ∑ k, U i k * conj (U j k) = if i = j then 1 else 0 := by
  rw [h]
  congr

open Matrix

private lemma unitary [DecidableEq I] : of U * (of U)ᴴ = 1 := by
  ext i j : 2
  exact (h.row _ _).trans Matrix.one_apply.symm

lemma adj : Fidelity (fun i j => conj (U j i)) := by
  classical
  have hm := mul_eq_one_comm.mp h.unitary
  intro i j
  simp only [starRingEnd_self_apply]
  exact (congrFun (congrFun hm i) j).trans Matrix.one_apply

lemma pair (x y : I → ℂ) :
    ∑ i, act U x i * conj (act U y i) = ∑ i, x i * conj (y i) := by
  classical
  change (x ᵥ* of U) ⬝ᵥ star (y ᵥ* of U) = x ⬝ᵥ star y
  rw [star_vecMul, dotProduct_mulVec, vecMul_vecMul, h.unitary, vecMul_one]

lemma iso (x : I → ℂ) : rss (act U x) = rss x := by
  have hs (y : I → ℂ) : ((rss y ^ 2 : ℝ) : ℂ) = ∑ i, y i * conj (y i) := by
    simp only [rss_sq, Complex.sq_norm, Complex.ofReal_sum, Complex.mul_conj]
  apply (sq_eq_sq₀ (rss_nonneg _) (rss_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [hs, hs, h.pair]

lemma inverse (x : I → ℂ) : act (fun i j => conj (U j i)) (act U x) = x := by
  classical
  change (x ᵥ* of U) ᵥ* (of U)ᴴ = x
  rw [vecMul_vecMul, h.unitary, vecMul_one]

lemma back (x : I → ℂ) : act U (act (fun i j => conj (U j i)) x) = x := by
  simpa using h.adj.inverse x

end Fidelity

end Cov

lemma Circular.fidelity {I : Type} [Fintype I] {U : I × Bool → I × Bool → ℂ}
    (h : Circular U) : Cov.Fidelity U := by
  intro i j
  rw [h.2]
  congr

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
