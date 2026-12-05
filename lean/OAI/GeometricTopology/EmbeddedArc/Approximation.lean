module

public import OAI.GeometricTopology.EmbeddedArc.Tangents
public import Mathlib.Geometry.Manifold.SmoothApprox

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding Module
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : parameterPlane → E}

abbrev parameterSquare := parameterInterval ×ˢ parameterInterval
abbrev terminalEdge := ({1} : Set ℝ) ×ˢ parameterInterval
lemma start_tick : (0 : ℝ) ∈ parameterInterval := left_mem_Icc.mpr zero_le_one
lemma last_tick : (1 : ℝ) ∈ parameterInterval := right_mem_Icc.mpr zero_le_one
lemma finish_in : terminalEdge ⊆ parameterSquare :=
    Set.prod_mono (singleton_subset_iff.mpr last_tick) Subset.rfl
lemma isCompact_square : IsCompact parameterSquare := isCompact_Icc.prod isCompact_Icc
lemma isCompact_terminalEdge : IsCompact terminalEdge := isCompact_singleton.prod isCompact_Icc

omit [NormedSpace ℝ E] in
lemma mapsTo_of_uniform_bound {S : Set parameterPlane} {U : Set E} (s : IsCompact S)
    (h : IsOpen U) (p : MapsTo f S U) (l : ContinuousOn f S) :
    ∀ᶠ ε in 𝓝 (0:ℝ),∀ z : parameterPlane→E, (∀x∈S, dist (z x) (f x)<ε)→ MapsTo z S U := by
 obtain ⟨r, v, q⟩ := (s.image_of_continuousOn l).exists_thickening_subset_open h (image_subset_iff.mpr p)
 filter_upwards [gt_mem_nhds v] with x f' g t; intro x e
 exact q (ball_subset_thickening (mem_image_of_mem _ e) _ ((t x e).trans f'))

lemma exists_smooth_approximation (ε : ℝ) (h : 0 < ε) {S : Set parameterPlane} (p : IsCompact S)
    (v : S ⊆ parameterSquare) (c : ContinuousOn f parameterSquare)
    {q : parameterPlane → E} (d : ∀ x ∈ S, SmoothNear q x) (m : EqOn f q S) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝ˢ S] q ∧ ∀x∈parameterSquare, dist (g x) (f x)<ε := by
 -- freeze by convex interpolation, then keep C^∞ here
 let t (x : ℝ) := max 0 (min 1 x)
 let F (y : parameterPlane) := f (t y.1, t y.2); have i x : t x ∈ parameterInterval := by simp [parameterInterval, t]
 have B : Continuous F := continuousOn_univ.mp (c.comp ((show Continuous (fun y : parameterPlane => (t y.1, t y.2)) from
   by unfold t; fun_prop).continuousOn) (fun y _ => ⟨i _, i _⟩))
 have H x (d : x ∈ parameterSquare) : F x = f x := by
   have D {x : ℝ} (v : x ∈ parameterInterval) : t x = x := by unfold t; rw [min_eq_right v.2, max_eq_right v.1]
   unfold F; rw [D d.1, D d.2]
 obtain ⟨z, z', j⟩ := exists_smooth_near_compact p d
 obtain ⟨g, G, w,-⟩ := B.exists_contDiff_approx ⊤ continuous_const (fun _ => h)
 obtain ⟨b, b', i,-, e, u⟩ := exists_smooth_cutoff p (isOpen_lt (z'.continuous.dist B) (f := fun y => dist (z y) (F y)) continuous_const)
   (fun x d => by change dist (z x) (F x)<ε; rw [H x (v d), j.self_of_nhdsSet d, m d, dist_self]; exact h )
 refine ⟨fun x => b x • z x+(1-b x) • g x, (b'.smul z').add ((contDiff_const.sub b').smul G),?_,?_⟩
 · filter_upwards [e, j] with x v w; simp [v, w]
 intro x d; rw [← H x d]; by_cases v : x ∈ tsupport b
 · exact (convex_ball (F x) ε) (i v) (w x) (u x).1 (sub_nonneg.mpr (u x).2) (add_sub_cancel _ _)
 simpa [image_eq_zero_of_notMem_tsupport v] using w x

variable [FiniteDimensional ℝ E] {U L B : Set E}

omit [FiniteDimensional ℝ E] in
/-- Build the initial smooth deformation, stationary at chosen collars. -/
theorem exists_relative_approximation {S : Set parameterPlane} (s : IsCompact S)
    (z : S ⊆ parameterSquare) {q : parameterPlane → E} (d : ∀ x ∈ S, SmoothNear q x) (m : EqOn f q S)
   (c : ContinuousOn f parameterSquare) (u : MapsTo f parameterSquare U) (k : IsOpen U) (w : MapsTo f terminalEdge B) (j : IsOpen B) :
   ∃ V, ContDiff ℝ ∞ V ∧ V =ᶠ[𝓝ˢ S] q ∧ MapsTo V parameterSquare U ∧ MapsTo V terminalEdge B := by
 obtain ⟨r,v,t,T⟩:= ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds ((mapsTo_of_uniform_bound isCompact_square k u c).and (mapsTo_of_uniform_bound isCompact_terminalEdge j w (c.mono finish_in))))).exists
 obtain ⟨g, a, b, H⟩ := exists_smooth_approximation r v s z c d m; exact ⟨g, a, b, t g H, T g (fun x d => H x (finish_in d))⟩

end
end GeometricTopology.EmbeddedArc

end

end OAI
