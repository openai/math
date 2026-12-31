module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tonality
import OAI.LieTheory.Langlands.SubTor.Spaces

/-!
# Normalized pinnings exist
-/

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

private theorem pair (hT : T.IsMax) (a : strings C) :
    ∃ e f : Alg G,
      f = -conj e ∧
      (∀ x, ⁅tone x,e⁆ = (⟪a.val,x⟫ : ℂ) • e) ∧
      (∀ x, ⁅tone x,f⁆ = -(⟪a.val,x⟫ : ℂ) • f) ∧
      ⁅e,f⁆ = tone (T.coroot a) := by
  obtain ⟨X,Y,h,hX,hY⟩ := hT.aux_triple (note_root a)
  let e : Alg G := ⟨(2⁻¹:ℝ) • X, -(2⁻¹:ℝ) • Y⟩
  refine ⟨e,-conj e,rfl,fun x => ?_,fun x => ?_,?_⟩
  · ext <;> simp [tone, e,hX,hY] <;> module
  · ext <;> simp [tone,e,hX,hY] <;> module
  · ext <;> simp [tone,e,h,← lie_skew Y X]
    module

theorem Harp.nonempty [RootGeometry.{0}] (hT : T.IsMax) (C : T.Chamber) :
    Nonempty (Harp C) := by
  choose e f swap he hf diag using pair hT (C := C)
  refine ⟨{
    h := tone
    e := e
    f := f
    max := hT
    h_eq := fun _ => rfl
    f_eq := swap
    he := fun x a => he a x
    hf := fun x a => hf a x
    diag := diag
    off := ?_
  }⟩
  intro a b ne
  have h : ⁅e a,f b⁆ ∈ T.rootSpace (a.val - b.val) := by
    rw [mem_via_tone]
    intro x
    rw [leibniz_lie,he,hf,smul_lie,lie_smul,inner_sub_left,Complex.ofReal_sub]
    module
  by_contra nz
  rcases root_or_zero _ h nz with eq | hr
  · exact ne (Subtype.ext (sub_eq_zero.mp eq))
  · exact diff_note a b hr

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
