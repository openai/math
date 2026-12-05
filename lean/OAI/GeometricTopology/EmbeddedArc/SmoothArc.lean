module

public import OAI.GeometricTopology.SmoothEmbedding.ClosedSets
public import Mathlib.Analysis.Normed.Module.HahnBanach

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Metric Filter Function Topology TopologicalSpace SmoothEmbedding
open scoped unitInterval NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev parameterInterval := Icc (0 : ℝ) 1
abbrev openInterval := Ioo (0 : ℝ) 1
abbrev arcImage (f : ℝ → E) := f '' parameterInterval

structure SmoothArc (f : ℝ → E) : Prop where
 smoothNear : ∀ x ∈ parameterInterval, SmoothNear f x
 deriv_ne_zero : ∀ x ∈ parameterInterval, deriv f x ≠ 0
 injective : InjOn f parameterInterval

namespace SmoothArc
variable {f : ℝ → E} (g : SmoothHomeomorph E) (p : SmoothArc f)
include p
lemma cont : ContinuousOn f parameterInterval := fun x u => (p.smoothNear x u).cont.continuousWithinAt
lemma compact : IsCompact (arcImage f) := isCompact_Icc.image_of_continuousOn p.cont
lemma shift : SmoothArc (g ∘ f) where
 smoothNear x k := (p.smoothNear x k).comp (g.regularAt (f x)).smoothNear
 deriv_ne_zero x k := by
   obtain ⟨A, b⟩ := (g.regularAt (f x)).invertible_derivative
   rw [(b.comp_hasDerivAt x (((p.smoothNear x k).contDiffAt.differentiableAt (by simp)).hasDerivAt)).deriv]; exact
    (EmbeddingLike.map_ne_zero_iff (f := A)).mpr (p.deriv_ne_zero x k)
 injective := g.homeomorph.injective.comp_injOn p.injective

theorem local_leftInverse [FiniteDimensional ℝ E] {x : ℝ} (u : x ∈ parameterInterval) :
    ∃ q : E→ℝ, SmoothNear q (f x) ∧ q =ᶠ[𝓝[arcImage f] (f x)] invFunOn f parameterInterval := by
 have z := p.smoothNear x u; let v := deriv f x
 obtain ⟨L,-, i⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr (p.deriv_ne_zero x u));
 let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (Units.mk0 ‖v‖ (norm_ne_zero_iff.mpr (p.deriv_ne_zero x u)))
 have b : RegularAt (L ∘ f) x := by
   refine ⟨z.comp (SmoothNear.of (ContinuousLinearMap.contDiff L)), A,?_⟩
   rw [show (A:ℝ→L[ℝ]ℝ)= ContinuousLinearMap.toSpanSingleton ℝ (L v) from ?_]
   · exact hasDerivAt_iff_hasFDerivAt.mp (L.hasFDerivAt.comp_hasDerivAt x (z.contDiffAt.differentiableAt (by simp)).hasDerivAt)
   ext; rw [i]; change ‖v‖*1 = 1*‖v‖; ring
 obtain ⟨e, h,-, r, t⟩ := RegularEmbedding.partialHomeomorph_of_compact (K := {x}) (⟨fun _ y => (mem_singleton_iff.mp y).symm ▸ b, fun _ h _ h' _ => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp h').symm⟩) isCompact_singleton
 have i : x ∈ e.source := h rfl
 refine ⟨e.symm ∘ L,SmoothNear.comp (f:=L) (SmoothNear.of (ContinuousLinearMap.contDiff L)) (show SmoothNear _ (L (f x)) by rw [show L (f x)=e x from (congrFun t x).symm]; exact (r.regularAt _ (e.map_source i)).smoothNear),?_⟩
 have K := (isCompact_Icc.inter_right e.open_source.isClosed_compl).image_of_continuousOn (p.cont.mono inter_subset_left)
 filter_upwards [nhdsWithin_le_nhds (K.isClosed.compl_mem_nhds (x := f x) (by rintro ⟨y, v, t⟩; exact v.2 ((p.injective v.1 u t).symm ▸ i))), self_mem_nhdsWithin] with y k l
 obtain ⟨x, w, rfl⟩ := l; rw [Function.comp_apply, show L (f x) = e x from (congrFun t x).symm, e.left_inv ?_, p.injective.leftInvOn_invFunOn w];
 exact Classical.byContradiction (fun v => k (mem_image_of_mem f (show x ∈ parameterInterval ∩ e.sourceᶜ from ⟨w, v⟩)))

/-- Global smooth readouts of the coordinate along an arc. -/
theorem exists_smooth_leftInverse [FiniteDimensional ℝ E] :
    ∃ r, ContDiff ℝ ∞ r ∧ LeftInvOn r f parameterInterval := by
 obtain ⟨r, h, t⟩ := exists_smooth_extension p.compact (f := invFunOn f parameterInterval) (fun y hy => by obtain ⟨x, u, rfl⟩ := hy; exact p.local_leftInverse u)
 exact ⟨r, h, fun x u => (t (mem_image_of_mem _ u)).trans (p.injective.leftInvOn_invFunOn u)⟩
end SmoothArc
end
end GeometricTopology.EmbeddedArc

end

end OAI
