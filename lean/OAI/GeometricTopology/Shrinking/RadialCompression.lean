module

public import OAI.GeometricTopology.Shrinking.Perturbation
public import Mathlib.Topology.Algebra.Module.Cardinality

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section
variable {X : Type*} [MetricSpace X] {bX U A : Set X} {x : X}

/-- Compression of the whole coordinator, not of the domain of either of the original
maps. Use open patches and specify both rims. `destination` is an arbitrarily small open
set in the coordinator. -/
structure NestedCompression (bX A destination : Set X) (x : X) where
  outerClosed : Set X
  outerOpen : Set X
  innerClosed : Set X
  innerOpen : Set X
  isClosed_outer : IsClosed outerClosed
  isClosed_inner : IsClosed innerClosed
  isOpen_outer : IsOpen outerOpen
  isOpen_inner : IsOpen innerOpen
  subset_destination : outerClosed ⊆ destination
  innerOpen_subset : innerOpen ⊆ innerClosed
  innerClosed_subset : innerClosed ⊆ outerOpen
  outerOpen_subset : outerOpen ⊆ outerClosed
  mem_inner : x ∈ innerOpen
  disjoint_outerShell : Disjoint (outerClosed \ outerOpen) A
  disjoint_innerShell : Disjoint (innerClosed \ innerOpen) A
  τ : X → X
  embed : IsClosedEmbedding τ
  range_compression : range τ = outerClosed
  preimage_outerOpen : τ ⁻¹' outerOpen = bXᶜ
  fixes_inner (x : X) : x ∈ innerClosed → τ x = x
  avoids_closure (x : X) : x ∈ outerOpen \ innerClosed → x ∈ τ '' A → x ∉ closure A
  avoids_image_closure (x : X) : x ∈ outerOpen \ innerClosed → x ∈ A → x ∉ closure (τ '' A)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Pinch helper
def radiusMap (a b : ℝ) (t : ℝ) := min t (a + ((b - a)/(1 - a)) * (t-a))
def radialCompression (a b : ℝ) (z : E) := (radiusMap a b ‖z‖ / ‖z‖) • z

variable {a b : ℝ} (d : 0 < a) (v : a < b) (h : b < 1)
include d v h
omit d in
theorem high : radiusMap a b 1 = b := by
  have e : 0 < 1-a := by linarith
  unfold radiusMap; rw [div_mul_cancel₀ _ e.ne', add_sub_cancel, min_eq_right h.le]
theorem low {t} (g : t ≤ a) : radiusMap a b t = t := by
  have f : (b-a)/(1-a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  apply min_eq_left; nlinarith
omit d in
theorem strictMono_radiusMap : StrictMono (radiusMap a b) := by
  intro t s k; unfold radiusMap
  have f : 0 < (b-a)/(1-a) := div_pos (by linarith) (by linarith)
  apply lt_min ((min_le_left ..).trans_lt k)
  exact (min_le_right ..).trans_lt (by gcongr)
omit [FiniteDimensional ℝ E] in
theorem norm_radialCompression {z : E} : ‖radialCompression a b z‖ = radiusMap a b ‖z‖ := by
  have l := low d v h d.le -- t=0
  rcases eq_or_ne z 0 with rfl|e
  · simp [radialCompression, l]
  have g := norm_pos_iff.mpr e
  have H := (strictMono_radiusMap v h) g
  rw [l] at H
  rw [radialCompression, norm_smul_of_nonneg (div_nonneg H.le g.le), div_mul_cancel₀ _ g.ne']
omit [FiniteDimensional ℝ E] in
theorem pin_lo {z : E} (c : ‖z‖ ≤ a) : radialCompression a b z = z := by
  rcases eq_or_ne z 0 with rfl|e; simp [radialCompression]
  simp [radialCompression, low d v h c, norm_ne_zero_iff.mpr e]
omit [FiniteDimensional ℝ E] in
theorem continuous_pin : Continuous (radialCompression a b : E → E) := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases g : x = 0
  · subst x; apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : E) d] with x hX using pin_lo d v h (mem_ball_zero_iff.mp hX).le
  unfold radialCompression radiusMap; fun_prop (disch := exact norm_ne_zero_iff.mpr g)
omit [FiniteDimensional ℝ E] in
theorem image_pin (x : E) (c : ‖x‖ ≤ 1) : ‖radialCompression a b x‖ ≤ b := by
  rw [norm_radialCompression d v h]
  exact ((strictMono_radiusMap v h).monotone c).trans (le_of_eq (high v h))
omit [FiniteDimensional ℝ E] in
theorem onto {x : E} (c : ‖x‖ ≤ b) : ∃ y : E, ‖y‖ ≤ 1 ∧ radialCompression a b y = x := by
  by_cases m : x = 0; subst x; exact ⟨0, by simp, by simp [radialCompression]⟩
  obtain ⟨t, u, k⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
    (show ContinuousOn (radiusMap a b) _ from (show Continuous (radiusMap a b) from by unfold radiusMap; fun_prop).continuousOn)
    (show ‖x‖ ∈ _ from by rw [high v h, low d v h d.le]; exact ⟨norm_nonneg _, c⟩)
  have f := norm_pos_iff.mpr m
  have g : 0 < t := by
    apply (strictMono_radiusMap v h).lt_iff_lt.mp; rwa [low d v h d.le, k]
  have s : ‖(t/‖x‖) • x‖ = t := by
    rw [norm_smul_of_nonneg (div_nonneg g.le f.le), div_mul_cancel₀ _ f.ne']
  refine ⟨(t/‖x‖) • x, s.le.trans u.2, ?_⟩
  rw [radialCompression, s, k, smul_smul, show ‖x‖ / t * (t / ‖x‖) = 1 by field_simp, one_smul]
omit [FiniteDimensional ℝ E] in
theorem inject_pin : Injective (radialCompression a b : E → E) := by
  intro x y k
  have p := (strictMono_radiusMap v h).injective (((norm_radialCompression (z := x) d v h).symm.trans (congrArg Norm.norm k)).trans
    (norm_radialCompression d v h))
  rw [radialCompression, radialCompression, p] at k
  by_cases T : 0 < ‖y‖
  · exact smul_right_injective E (div_pos ((low d v h d.le) ▸ (strictMono_radiusMap v h) T) T).ne' k
  have t := le_antisymm (le_of_not_gt T) (norm_nonneg _)
  rw [norm_eq_zero.mp (p.trans t), norm_eq_zero.mp t]

omit d v h

theorem exists_nestedCompression {x : Ball E} {A U : Set (Ball E)} (hU : U ∈ 𝓝 x) (o : U ⊆ rimᶜ)
    (f : A.Countable)
    (s : IsNowhereDense A) : Nonempty (NestedCompression rim A U x) := by
  obtain ⟨p, g, r⟩ := recenter_all x (o (mem_of_mem_nhds hU))
  let F := p.symm
  have V (x : Ball E) : p x ∉ rim ↔ x ∉ rim := onto_self p (U := rimᶜ) (fun z => r z ∘ (by simp)) x
  have L : p ⁻¹' U ∈ 𝓝 center := p.continuous.continuousAt.preimage_mem_nhds (g.symm ▸ hU)
  obtain ⟨ε, k, i⟩ := Metric.mem_nhds_iff.mp L
  let cut (x : Ball E) := ‖(F x).val‖
  have c : Continuous cut := by unfold cut; fun_prop
  have W : ∀ d > (0 : ℝ), ∃ b ∈ Ioo 0 d, b ∉ cut '' A := fun d q =>
    (Set.Countable.dense_compl ℝ (f.image cut)).inter_open_nonempty (Ioo 0 d) isOpen_Ioo (nonempty_Ioo.mpr q)
  obtain ⟨b, rB, vb⟩ := W (min ε 1) (lt_min k zero_lt_one)
  obtain ⟨a, rA, va⟩ := W b rB.1
  have a0 : 0 < a := rA.1
  have h : a < b := rA.2
  have b1 := rB.2.trans_le (min_le_right ..)
  let t (z : Ball E) : Ball E :=
    ⟨radialCompression a b z.val, mem_closedBall_zero_iff.mpr ((image_pin a0 h b1 z.val (ball_bound z)).trans b1.le)⟩
  let τ := ⇑p ∘ t ∘ F
  have embed : IsClosedEmbedding τ := (show Continuous τ from p.continuous.comp
    (((continuous_pin a0 h b1).comp continuous_subtype_val).subtype_mk (fun _ => (t _).prop) |>.comp
      F.continuous)).isClosedEmbedding (Injective.comp p.injective (Injective.comp (fun z y H =>
      Subtype.ext (inject_pin a0 h b1 (congrArg Subtype.val (show t z = t y from H)))) F.injective))
  let B := cut ⁻¹' Iic b
  let bOpen := cut ⁻¹' Iio b
  let D := cut ⁻¹' Iic a
  have m (z : Ball E) : cut (τ z) = radiusMap a b (cut z) := by
    unfold cut τ F
    rw [Function.comp_apply, Homeomorph.symm_apply_apply]; exact norm_radialCompression a0 h b1
  have K : range τ = B := by
    ext z; constructor
    · rintro ⟨y, rfl⟩
      change cut (τ y) ≤ b; rw [m]
      exact (strictMono_radiusMap h b1).monotone (ball_bound _) |>.trans (le_of_eq (high h b1))
    intro k
    obtain ⟨y,s,r⟩ := onto a0 h b1 k -- argument implicit?
    refine ⟨p ⟨y, mem_closedBall_zero_iff.mpr s⟩, ?_⟩
    unfold τ; simp only [Function.comp_apply, F, Homeomorph.symm_apply_apply]
    exact (congrArg p (Subtype.ext r)).trans (p.apply_symm_apply _)
  have aperture : bOpen ⊆ B := preimage_mono Iio_subset_Iic_self
  have cap : D ⊆ bOpen := preimage_mono (Iic_subset_Iio.mpr h)
  have W : B ⊆ U := by
    intro z d; have v : dist (F z) center < ε := by
      rw [dist_zero]; exact (show cut z ≤ b from d).trans_lt (rB.2.trans_le (min_le_left ..))
    exact p.apply_symm_apply z ▸ i v
  let P := bOpen \ D
  have k : IsOpen P := (isOpen_Iio.preimage c).sdiff (isClosed_Iic.preimage c)
  obtain ⟨θ, R, rQ, W'⟩ := exists_local_perturbation (U := P) (pushes k (sdiff_subset.trans (aperture.trans (W.trans o))))
    (f.image τ) f (embed.toIsEmbedding.toIsInducing.isNowhereDense_image s) s
  have T (S : Set (Ball E)) (d : P ⊆ S) (x : Ball E) : θ x ∈ S ↔ x ∈ S :=
    onto_self θ (fun _ h => R _ (notMem_subset d h)) x
  refine ⟨{
    outerClosed := B
    innerClosed := D
    outerOpen := bOpen
    innerOpen := cut ⁻¹' Iio a
    isClosed_outer := isClosed_Iic.preimage c
    isClosed_inner := isClosed_Iic.preimage c
    isOpen_outer := isOpen_Iio.preimage c
    isOpen_inner := isOpen_Iio.preimage c
    subset_destination := W
    innerOpen_subset := preimage_mono Iio_subset_Iic_self
    innerClosed_subset := cap
    outerOpen_subset := aperture
    mem_inner := ?_
    disjoint_outerShell := disjoint_left.mpr (fun z h k => vb ⟨z, k, le_antisymm h.1 (le_of_not_gt h.2)⟩)
    disjoint_innerShell := disjoint_left.mpr (fun z h k => va ⟨z, k, le_antisymm h.1 (le_of_not_gt h.2)⟩)
    τ := θ ∘ τ
    embed := θ.isClosedEmbedding.comp embed
    range_compression := ?_
    preimage_outerOpen := ?_
    fixes_inner := ?_
    avoids_closure := ?_
    avoids_image_closure := ?_ }⟩
  · change ‖(p.symm x).val‖ < a; rw [← g, p.symm_apply_apply]; simpa [center]
  · rw [range_comp, K]
    ext z; rw [← θ.apply_symm_apply z, θ.injective.mem_set_image, T B (sdiff_subset.trans aperture)]
  · ext z; change θ (τ z) ∈ bOpen ↔ _
    rw [T bOpen sdiff_subset]; change cut (τ z)<b ↔ _
    rw [m]
    trans radiusMap a b (cut z) < radiusMap a b 1
    · rw [high h b1]
    rw [(strictMono_radiusMap h b1).lt_iff_lt]
    exact ((within_ball (F z)).symm.trans (by simpa [F] using (V (F z)).symm))
  · intro z hD; change θ (τ z) = z
    rw [show τ z = z from (congrArg p (Subtype.ext (pin_lo a0 h b1 hD))).trans (p.apply_symm_apply _)]
    exact R _ (fun h => h.2 hD)
  · rintro z h1 a'; rw [image_comp] at a'; obtain ⟨y, h, rfl⟩ := a'
    exact rQ y h ((onto_self θ R y).1 h1)
  intro z a k
  rw [image_comp, ← Homeomorph.image_closure]
  simpa [Homeomorph.image_eq_preimage_symm] using W' z k a  -- W' applied z in P

end
end GeometricTopology.Shrinking

end

end OAI
