module

public import OAI.GeometricTopology.Shrinking.Diagram
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Metric Filter
open scoped NNReal

set_option autoImplicit false
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {b a : Ball E} {r : ℝ}

lemma onto_self (p : X ≃ₜ X) {U : Set X} (h : ∀ x, x ∉ U → p x = x) (x : X) : p x ∈ U ↔ x ∈ U := by
  by_cases xU : x ∈ U
  · refine iff_of_true ?_ xU; by_contra q; exact q ((p.injective (h _ q).symm) ▸ xU) -- direction?
  rw [h x xU]

theorem push {x y : E} (d : dist y x < r) :
    ∃ t : E ≃ₜ E, t x = y ∧ ∀ z, z ∉ ball x r → t z = z := by
  have h : 0 < r := lt_of_le_of_lt dist_nonneg d
  let m := r⁻¹ • (y-x)
  have f : ‖m‖ < 1 := by rw [dist_eq_norm] at d; simpa [m, norm_smul_of_nonneg (inv_pos.mpr h).le,
    ← div_eq_inv_mul, div_lt_one h] using d
  let θ (z : E) := max (r-dist z x) 0
  let i := ContinuousLinearEquiv.refl ℝ E
  let F (z : E) := z + θ z • m
  have g : ApproximatesLinearOn F (i : E →L[ℝ] E) univ ‖m‖₊ := by
    intro a _ b _
    change ‖a + θ a • _ - (b+θ b • _) - (a-b)‖ ≤ ‖m‖ * ‖a-b‖
    rw [show a + θ a • _ - (b+θ b • _) - (a-b) = (θ a-θ b) • m by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_trans (abs_max_sub_max_le_abs ..)
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← dist_eq_norm]; apply abs_dist_sub_le
  have k : Subsingleton E ∨ ‖m‖₊ < ‖(i.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with e|e; exact Or.inl e
    right; change _ < ‖(ContinuousLinearMap.id ℝ E)‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]; exact_mod_cast f
  refine ⟨g.toHomeomorph F k, ?_, fun z b => ?_⟩
  · change x + θ x • m = y; rw [show θ x = r by simp [θ, h.le]]; simp [m, h.ne']
  change z + θ z • _ = _; rw [show θ z = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt b))]; simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem preserves_box {U : Set E} (t : E ≃ₜ E) (h : U ⊆ closedUnitBall E)
    (s : ∀ z, z ∉ U → t z = z) : ∀ x, x ∈ closedUnitBall E ↔ t x ∈ closedUnitBall E := by
  intro x; by_cases b : x ∈ U
  · exact iff_of_true (h b) (h ((onto_self t s x).mpr b))
  rw [s x b]

/-- Use a genuinely open part of the *closed* ball. Need it about any interior point.
The map in `push` is only TOP. In the `center` case this also recenters as far as desired.
-/
theorem recenter (h : ball b.val r ⊆ closedUnitBall E) (d : dist a b < r) :
    ∃ t : Ball E ≃ₜ Ball E, t b = a ∧ ∀ x, r ≤ dist x b → t x = x := by
  obtain ⟨t, u, v⟩ := push (x := b.val) (y := a.val) (r := r) d
  exact ⟨t.subtype (preserves_box t h v), Subtype.ext u, fun x k => Subtype.ext (v x.val (not_lt.mpr k))⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma dist_zero (x : Ball E) :
    dist x center = ‖x.val‖ := by rw [Subtype.dist_eq]; exact dist_zero_right ..

/-- The center can move to any interior point, while fixing even the rim pointwise. -/
theorem recenter_all (x : Ball E) (h : x ∉ rim) :
    ∃ t : Ball E ≃ₜ Ball E, t center = x ∧ ∀ y ∈ (rim : Set (Ball E)), t y = y := by
  obtain ⟨t, u, v⟩ := recenter (r := 1) ball_subset_closedBall (show dist x center < 1 from
    (dist_zero x).symm ▸ (within_ball x).1 h)
  exact ⟨t, u, fun x h => v x ((dist_zero x).symm ▸ ge_of_eq h)⟩

omit [FiniteDimensional ℝ E] in
lemma some_radius (u : b ∉ rim) : ∀ᶠ r : ℝ in 𝓝 0, ball b.val r ⊆ closedUnitBall E := by
  have V : (closedUnitBall E) ∈ 𝓝 b.val := mem_interior_iff_mem_nhds.mp (by
    rw [closedUnitBall, interior_closedBall _ one_ne_zero]; exact mem_ball_zero_iff.mpr ((within_ball b).1 u))
  obtain ⟨r, j, k⟩ := Metric.mem_nhds_iff.mp V
  exact ((gt_mem_nhds j) : {x : ℝ | _} ∈ 𝓝 _).mono fun t a => subset_trans (ball_subset_ball (show t < r from a).le) k

end
end GeometricTopology.Shrinking

end

end OAI
