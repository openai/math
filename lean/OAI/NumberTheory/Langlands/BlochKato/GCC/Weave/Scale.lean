module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tonality
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Prescribing values along the simple roots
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

open InnerProductSpace

theorem dual_family {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {v : ι → V} (h : LinearIndependent ℝ v) (u : ι → ℝ) :
    ∃ x, ∀ i, ⟪v i, x⟫ = u i := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ u ∘ₗ h.repr).exists_extend
  refine ⟨(toDual ℝ V).symm g.toContinuousLinearMap, fun i => ?_⟩
  rw [real_inner_comm,toDual_symm_apply]
  let a : Submodule.span ℝ (Set.range v) := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  change (g ∘ₗ (Submodule.span ℝ (Set.range v)).subtype) a = _
  rw [hg,LinearMap.comp_apply,h.repr_eq_single i a rfl,Finsupp.linearCombination_single,one_smul]

variable [RootGeometry.{0}]

theorem dual_notes (hT : T.IsMax) (u : strings C → ℝ) :
    ∃ x : T.h, ∀ a : strings C, ⟪a.val,x⟫ = u a :=
  dual_family (C.li_simple hT) u

theorem dual_coroots (hT : T.IsMax) (u : strings C → ℝ) :
    ∃ x : T.h, ∀ a : strings C, ⟪T.coroot a,x⟫ = u a := by
  obtain ⟨x,hx⟩ := dual_notes hT (fun a => ⟪a.val,a.val⟫/2 * u a)
  refine ⟨x,fun a => ?_⟩
  have ne := (real_inner_self_pos.mpr (note_nonzero a)).ne'
  rw [SubTor.coroot,real_inner_smul_left,hx]
  field_simp

theorem phases (hT : T.IsMax) (u : strings C → ℂ) (hn : ∀ a, ‖u a‖ = 1) :
    ∃ t : T.S, ∀ a : strings C, T.char a t = u a := by
  obtain ⟨x,hx⟩ := dual_notes hT (fun a => (u a).arg)
  refine ⟨T.exp x,fun a => ?_⟩
  rw [T.char_exp (T.root_mem_X (note_root a)),hx]
  simpa [hn] using Complex.norm_mul_exp_arg_mul_I (u a)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
