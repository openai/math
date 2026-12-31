module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tonality

/-!
# Orbit sums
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

variable [RootGeometry.{0}]
variable [Fintype T.W]

omit [IsCompactLie G] [RootGeometry] in
theorem orbit_fixed (x : T.h) (w : T.W) :
    w.val (∑ u : T.W, u.val x) = ∑ u : T.W, u.val x := by
  rw [map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft w) (fun u => u.val x)

theorem orbit_flat (hT : T.IsMax) (x : T.h) {a} (ha : a ∈ T.roots) :
    ⟪T.coroot a, ∑ u : T.W, u.val x⟫ = 0 := by
  have eq : T.refl a (∑ u : T.W, u.val x) = _ :=
    orbit_fixed x ⟨_,hT.refl_mem_W ha⟩
  rw [T.refl_apply] at eq
  exact (smul_eq_zero.mp (sub_eq_self.mp eq)).resolve_right (T.mem_roots.mp ha).1

theorem orbit_height (hT : T.IsMax) (C : T.Chamber) (x : T.h) :
    ∑ u : T.W, ⟪u.val x,C.rho⟫ = 0 := by
  rw [← sum_inner,real_inner_comm,SubTor.Chamber.rho,real_inner_smul_left,sum_inner]
  rw [Finset.sum_eq_zero,mul_zero]
  intro a ha
  have nz := (T.mem_roots.mp (C.pos_subset ha)).1
  have h := orbit_flat hT x (C.pos_subset ha)
  rw [SubTor.coroot,real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left
    (div_ne_zero (by norm_num) (real_inner_self_pos.mpr nz).ne')

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
