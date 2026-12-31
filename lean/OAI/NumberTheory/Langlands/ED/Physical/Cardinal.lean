module

public import OAI.NumberTheory.Langlands.ED.Physical.Gyro
public import OAI.NumberTheory.Langlands.ED.Physical.Voyager

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open scoped Quaternion

def relabel (u : ℍ ≃ₗᵢ[ℝ] ℍ) : Labels ≃ Labels :=
  Equiv.subtypeEquiv (quat.trans (u.toLinearEquiv.toEquiv.trans quat.symm)) (fun x => by
    simp [unit_iff])

/-- Any test family after isometric quaternion-automorphism
relabeling is a physical family with all the contraction formulas. -/
def Calibrated (s : Scalar R) (t : Tests R) : Prop :=
  ∃ u : ℍ ≃ₗᵢ[ℝ] ℍ, (∀ x y, u (x*y) = u x * u y) ∧
    IsPhysical s (t ∘ (relabel u).symm) ∧
    Voyager s (t ∘ (relabel u).symm)

variable [Division.Laws] [PencilExtension.{0}] [R.Coherent] [AnomalyAPI]

theorem Armada.calibrated (v : s.Valid) {t : Tests R} (a : Armada s t) : Calibrated s t := by
  obtain ⟨u,m,e⟩ := (a.preserves v).multiplicative
  have h (x : Labels) : bearing s (t ((relabel u).symm x)) = x.val := by
    obtain ⟨y,rfl⟩ := (relabel u).surjective x
    rw [Equiv.symm_apply_apply]
    change heading s t y = quat.symm (u (quat y.val))
    rw [e,quat.symm_apply_apply]
  have k : IsPhysical s (t ∘ (relabel u).symm) := physical_of_bearing v (fun _ => a.test _) h
  refine ⟨u,m,k,k.test,k.cycles,fun q => ?_⟩
  rw [glance_read v (k.test q)]
  exact congrArg Label.z (h q)

end OAI.NumberTheory.Langlands.ED.Physical
