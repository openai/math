module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Scale
public import OAI.LinearAlgebra.Langlands.Complexif.Linear

/-!
# Phase rigidity for a torus-fixing Lie endomorphism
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

open LinearAlgebra.Langlands

variable [RootGeometry.{0}] (p : Harp C)

theorem h_ne (a : strings C) : p.h (T.coroot a) ≠ 0 := by
  rw [p.h_eq,tone]
  refine smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
  intro h
  have : T.coroot a = 0 := Subtype.ext (congrArg Complexif.re h)
  simpa [this] using note_two a

theorem e_ne (a : strings C) : p.e a ≠ 0 := by
  intro h
  apply p.h_ne a
  rw [← p.diag,h,zero_lie]

variable (d : LieAlg G →ₗ⁅ℝ⁆ LieAlg G)
local notation "D" => Complexif.map d.toLinearMap

omit [IsCompactLie G] [RootGeometry] in
private theorem bracket (v w) :
    D ⁅v,w⁆ = ⁅D v,D w⁆ := by
  ext <;> simp

theorem phase (fix : ∀ x : T.h, d x.val = x.val) (a : strings C) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ D (p.e a) = c • p.e a := by
  have tone_fix x : D (p.h x) = p.h x := by
    rw [p.h_eq,tone,map_smul,map_incl]
    rw [show d.toLinearMap x.val = x.val from fix x]
  have rt : D (p.e a) ∈ T.rootSpace a := by
    rw [mem_via_tone]
    intro x
    rw [← p.h_eq]
    calc
      _ = ⁅D (p.h x),D (p.e a)⁆ := by rw [tone_fix]
      _ = _ := by rw [← bracket,p.he,map_smul]
  have eq : ℂ ∙ p.e a = T.rootSpace a := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (p.e_root a))
    · rw [finrank_span_singleton (p.e_ne a),p.max.finrank_rootSpace (note_root a)]
  rw [← eq] at rt
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp rt
  refine ⟨c,?_,hc.symm⟩
  have fm : D (p.f a) = starRingEnd ℂ c • p.f a := by
    have mm v : D (conj v) = conj (D v) := by ext <;> simp
    rw [p.f_eq,map_neg,mm,←hc,map_smulₛₗ,smul_neg]
  have h := bracket d (p.e a) (p.f a)
  rw [p.diag,tone_fix,←hc,fm,smul_lie,lie_smul,p.diag,smul_smul] at h
  have hn : c * starRingEnd ℂ c = 1 := by
    apply smul_left_injective ℂ (p.h_ne a)
    dsimp only
    rw [one_smul,←h]
  have hp := congrArg norm hn
  simp at hp
  nlinarith [norm_nonneg c]

theorem match_torus (fix : ∀ x : T.h, d x.val = x.val) :
    ∃ t : T.S, ∀ a,
      d (p.e a).re = LieAlg.Ad t.val (p.e a).re ∧
      d (p.e a).im = LieAlg.Ad t.val (p.e a).im := by
  choose c norm phase using p.phase d fix
  obtain ⟨t,ht⟩ := phases p.max c norm
  refine ⟨t,fun a => ?_⟩
  have h := T.Ad_rootSpace (p.e_root a) t
  rw [ht,← phase] at h
  exact ⟨congrArg Complexif.re h.symm,congrArg Complexif.im h.symm⟩

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
