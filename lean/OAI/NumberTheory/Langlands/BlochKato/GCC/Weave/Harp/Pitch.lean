module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Volume
public import OAI.LieTheory.Langlands.HWAPI

/-!
# Compatibility with highest weights
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

namespace Harp
variable [ConnectedSpace G] [HWTheory.{0}] (p : Harp C)

variable (σ : UDual G)

omit [ConnectedSpace G] in
theorem weight (m : T.h) (v : σ.Space) :
    (listen p σ.urep).Weight m v ↔ (show σ.rep from v) ∈ T.weightSpace σ.rep m := by
  change _ ↔ ∀ x, σ.urep.act (T.exp x).val v = Complex.exp (⟪m,x⟫ * I) • v
  constructor
  · intro hw x
    rw [T.coe_exp,σ.urep.act_exp]
    apply exp_eigen
    rw [hears_h _ p,hw,smul_smul,mul_comm I]
  intro hx x
  have h : σ.diffAct x.val v = (⟪m,x⟫ * I : ℂ) • v := by
    refine eigen_of_exp _ _ _ (fun t => ?_)
    have ht := hx (t • x)
    rw [T.coe_exp,σ.urep.act_exp,Submodule.coe_smul_of_tower,map_smul,
      real_inner_smul_right,Complex.ofReal_mul,mul_assoc] at ht
    exact ht
  rw [hears_h _ p,mul_comm _ I,← smul_smul] at h
  exact smul_right_injective _ Complex.I_ne_zero h

omit [ConnectedSpace G] in
theorem weights (m : T.h) :
    m ∈ T.weights σ.val ↔ ∃ v, v ≠ 0 ∧ (listen p σ.urep).Weight m v := by
  rw [T.mem_weights]
  constructor
  · intro h
    obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨v,nz,(p.weight ..).mpr hv⟩
  · rintro ⟨v,nz,hv⟩ k
    have mem := (p.weight ..).mp hv
    change T.weightSpace σ.rep m = ⊥ at k
    rw [k] at mem
    exact nz mem

theorem high :
    ∃ v, v ≠ 0 ∧ (listen p σ.urep).High (C.highest σ) v := by
  obtain ⟨v,nz,hv⟩ := (p.weights ..).mp (C.highest_mem_weights p.max σ)
  refine ⟨v,nz,hv,fun a => ?_⟩
  by_contra k
  have le := C.rootLE_highest p.max σ ((p.weights ..).mpr ⟨_,k,hv.up a⟩)
  have rho := C.strict_rho p.max
  have lt := le.inner_lt (by simpa using note_nonzero a) rho
  rw [inner_add_left] at lt
  exact (not_lt_of_ge (le_add_of_nonneg_right (rho _ (note_pos a)).le)) lt

include p in
theorem gap (a : strings C) :
    ∃ σ : UDual G, C.highest σ - a.val ∈ T.weights σ.val := by
  have hm : (2 : ℝ) • C.rho ∈ T.X := by
    rw [SubTor.Chamber.rho,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
    exact T.X.sum_mem fun _ h => T.root_mem_X (C.pos_subset h)
  have dm : C.Dominant ((2 : ℝ) • C.rho) := by
    intro b hb
    rw [inner_smul_right]
    exact mul_nonneg (by norm_num) (C.strict_rho p.max _ hb).le
  obtain ⟨σ,h⟩ := C.exists_highest p.max hm dm
  obtain ⟨v,nz,hv⟩ := p.high σ
  refine ⟨σ,(p.weights ..).mpr ⟨_,?_,hv.wt.dn a⟩⟩
  intro k
  have d := (listen p σ.urep).diag a v
  rw [k,hv.up,map_zero,map_zero,zero_add,hv.wt,h,real_inner_smul_left,
    real_inner_comm,C.coroot_rho p.max a.property,mul_one] at d
  exact (smul_ne_zero (by norm_num : ((2:ℝ):ℂ) ≠ 0) nz) d.symm

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
