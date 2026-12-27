module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
# Minimality of the real palette, and invariance
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory P3.Vol

variable (R : Realization) (S : Set ℝ)

theorem realSupport_le_iff (A : Subalgebra ℝ (End R.W.arch))
    (c : IsClosed (A : Set (End R.W.arch))) :
    R.realSupport S ≤ A ↔ ∀ a ∈ R.Λsupport S, R.W.actArch a ∈ A := by
    refine ⟨fun h _ ha ↦ h (R.arch_of_mem_Λsupport ha), fun h ↦ ?_⟩
    rw [Contract.eq_realSupport]
    rw [Contract.eq_Λsupport] at h
    exact R.program.real_le c h

variable (U : R.W.arch.Space)

theorem invariant_Λ_iff :
    (∀ x ∈ R.realSupport S, U.push x.asHom ≤ U) ↔
      ∀ a ∈ R.Λsupport S, U.push (R.W.actArch a).asHom ≤ U := by
  have e (f) : U.push f ≤ U ↔ (U.ι ≫ f) ≫ U.π = 0 :=
    by rw [Ban.Space.comp_π_eq_zero_iff, Ban.Space.range_ι_comp]
  let A : Subalgebra ℝ (End R.W.arch) := {
    carrier := {x | U.push x.asHom ≤ U}
    add_mem' {x y} hx hy := by
      refine (e (x.asHom + y.asHom)).mpr ?_
      rw [Preadditive.comp_add, Preadditive.add_comp, (e x.asHom).mp hx, (e y.asHom).mp hy, add_zero]
    mul_mem' {x y} hx hy := by
      change U.push (y.asHom ≫ x.asHom) ≤ U
      rw [Ban.Space.push_comp]
      exact (Ban.Space.push_mono x.asHom (a := U.push y.asHom) (b := U) hy).trans hx
    algebraMap_mem' r := by
      change U.push (algebraMap ℝ (End R.W.arch) r).asHom ≤ U
      rw [e]
      change (U.ι ≫ (r • 𝟙 _)) ≫ U.π = 0
      simp }
  refine R.realSupport_le_iff S A ?_
  change IsClosed {x : End R.W.arch | U.push x.asHom ≤ U}
  simp_rw [e]
  exact isClosed_eq
    (continuous_cost_comp (continuous_cost_comp continuous_const continuous_id) continuous_const)
    continuous_const

theorem invariant_iff :
    (∀ x ∈ R.realSupport S, U.push x.asHom ≤ U) ↔
      ∀ T ⊆ S, T.Countable → ∀ x ∈ R.realSupport T, Tame x.asHom → U.push x.asHom ≤ U := by
  refine ⟨fun h _ ht _ x hx _ ↦ h x (R.realSupport_mono ht hx), fun h ↦ ?_⟩
  rw [invariant_Λ_iff]
  intro a ha
  obtain ⟨T,ht,ct,ha⟩ := R.Λsupport_countable ha
  exact h T ht ct _ (R.arch_of_mem_Λsupport ha) (R.W.isTame_act a).arch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
