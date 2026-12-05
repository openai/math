module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.CompressUnions

/-! Compact subsets of images of immersions. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {f : ℝ → E} {x : ℝ}

lemma smoothAt_and_deriv_ne_zero (a : ImmersionAt f x) : SmoothNear f x ∧ deriv f x ≠ 0 := by
 obtain ⟨g, h, j, u⟩ := a.exists_leftInverseGerm
 have m : SmoothNear f x := smoothAt_iff.mp h
 have r : SmoothNear g (f x) := smoothAt_iff.mp j
 have d := (r.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (m.contDiffAt.differentiableAt (by simp)).hasDerivAt

 refine ⟨m, fun v =>?_⟩
 have e := d.deriv
 rw[u.deriv_eq, v, map_zero, deriv_id] at e
 exact one_ne_zero e

variable {U N : Set E} {t a b : ℝ}
variable {W : Set ℝ}

variable [Nontrivial E]
omit [Nontrivial E] in
lemma ExtendsArcs.immersionAt
    (q : InessentialOpenSet U N)
    {S : Set ℝ} (o : IsOpen S) (v : t ∈ S)
    (p : EmbeddingOn f S) (n : MapsTo f S N) :
    ∃ V ∈ 𝓝 t, ExtendsArcs U N (f '' V) := by
 obtain ⟨δ, d, e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds v)
 let a := t-δ; let b := t+δ
 have l : a<t := sub_lt_self _ d
 have r : t<b := lt_add_of_pos_right _ d
 let h := (AffineMap.lineMap (k := ℝ) a b)
 have ha := l.trans r
 have k : h '' parameterInterval = closedBall t δ := by
   rw[Real.closedBall_eq_Icc, ← segment_eq_Icc ha.le]
   exact (segment_eq_image_lineMap ℝ a b).symm
 have u : MapsTo h parameterInterval S := image_subset_iff.mp (k ▸ e)
 have jr : SmoothArc ⇑h := embeddedArc_lineMap ha.ne

 have w x m := smoothAt_and_deriv_ne_zero (p.immersionAt _ (u (x := x) m))
 have c : SmoothArc (f ∘ h) := by
    refine ⟨fun x m => (jr.smoothNear _ m).comp (w x m).1,?_, p.injOn.comp jr.injective u⟩
    intro x j
    rw[deriv.scomp, smul_ne_zero_iff]
    exact ⟨jr.deriv_ne_zero x j, (w x j).2⟩
    · exact (w x j).1.contDiffAt.differentiableAt (by simp)
    exact (jr.smoothNear x j).contDiffAt.differentiableAt (by simp)
 exact ⟨_, k ▸ closedBall_mem_nhds t d, show ExtendsArcs U N (f '' (h '' parameterInterval)) by
     rw [←image_comp]; exact extendsArcs_arc q c (n.comp u)⟩

def LocallyImmersed (f : ℝ → E) (W : Set ℝ) :=
  ∀x∈W,∃g, ImmersionAt g x∧ f=ᶠ[𝓝[W]x]g

omit [Nontrivial E] in
theorem graphNeighborhood_of_immersed (k : IsCompact W) (h : LocallyImmersed f W) :
    HasGraphNeighborhood (f '' W) := by
 intro U N q t
 have r (x : W) :∃ V ∈ 𝓝 x.val, ExtendsArcs U N (f '' (W ∩ V)) := by
    obtain ⟨g, b, e⟩ := h x x.prop
    have u : g⁻¹' N ∈ 𝓝 x.val := (b.smoothAt.continuousAt.eventually (q.openSet.eventually_mem (show g x.val ∈ N from
        t ⟨_, x.prop, e.eq_of_nhdsWithin x.prop⟩)))
    obtain ⟨L, l, m, p⟩ := b.embeddingOn_singleton.extends_to_open isCompact_singleton
    have z := l.inter (isOpen_interior (s := g⁻¹' N))
    obtain ⟨S, v, d⟩ := ExtendsArcs.immersionAt q z ⟨m rfl, mem_interior_iff_mem_nhds.mpr u⟩ (p.mono inter_subset_left)
         (inter_subset_right.trans interior_subset)
    obtain ⟨Y, y, w⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
    refine ⟨S ∩ Y, inter_mem v y, d.mono ?_⟩
    rintro _ ⟨x, h, rfl⟩
    exact ⟨_, h.2.1, (w ⟨h.2.2, h.1⟩).symm⟩

 choose V y z using r
 obtain ⟨B, b⟩ := k.elim_finite_subcover (interior ∘ V)
     (fun _ => isOpen_interior)
     (fun x h => mem_iUnion.mpr ⟨⟨_, h⟩, mem_interior_iff_mem_nhds.mpr (y ⟨_, h⟩)⟩)
 apply ExtendsArcs.mono (ExtendsArcs.biUnion B.finite_toSet (fun i _ => z i))
 rintro _ ⟨x, h, rfl⟩
 obtain ⟨i, t, v⟩ := mem_iUnion₂.mp (b h)
 exact mem_iUnion₂.mpr ⟨i, t, x, ⟨h, interior_subset v⟩, rfl⟩

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
