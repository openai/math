import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
On a set where the derivative vanishes, a smooth map satisfies a local cubic bound. The Hausdorff
dimension of the image is at most one third that of the set.
-/

namespace OAI.Analysis.CriticalValues

open scoped ContDiff _root_.Topology NNReal
open Set Filter

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : E}

lemma along_segment {w : E} (h : w ∈ segment ℝ x y) :
    ∃ t ∈ Icc (0 : ℝ) 1, w-x = t • (y-x) := by
  rw [segment_eq_image] at h
  obtain ⟨t, k, rfl⟩ := h
  refine ⟨t, k, ?_⟩
  dsimp only
  rw [sub_smul, one_smul, smul_sub]
  abel

lemma norm_smul_le_of_mem_unitInterval (v : G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma norm_sub_le_of_mem_segment {w : E} (h : w ∈ segment ℝ x y) : ‖w-x‖ ≤ ‖y-x‖ := by
  obtain ⟨t, b, e⟩ := along_segment h
  exact e.symm ▸ norm_smul_le_of_mem_unitInterval (y-x) b

variable {K : ℝ≥0} {s : Set E}

lemma quadratic_bound_on_segment {g : E → G}
    (hx : g x = 0) (hy : g y = 0) (e : segment ℝ x y ⊆ s)
    (d : ∀ v ∈ s, DifferentiableAt ℝ g v)
    (l : LipschitzOnWith K (fderiv ℝ g) s)
    (w) (h : w ∈ segment ℝ x y) :
    ‖g w‖ ≤ 2*(K*‖y-x‖*‖y-x‖) := by
  let a := fderiv ℝ g x
  have r : ∀ z ∈ segment ℝ x y, ‖g z - a (z-x)‖ ≤ K*‖y-x‖*‖y-x‖ := by
    intro z hz
    have b (u) (hu : u ∈ segment ℝ x y) :
        ‖fderiv ℝ g u - a‖ ≤ K*‖y-x‖ :=
      calc
        _ ≤ K * ‖u-x‖ := by
          rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
          exact l.dist_le_mul _ (e hu) _ (e (left_mem_segment ..))
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hu) K.coe_nonneg
    have v := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun k i => d k (e i)) b (left_mem_segment ..) hz
    rw [hx, sub_zero] at v
    exact v.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (by positivity))
  have m := r _ (right_mem_segment ..)
  rw [hy, zero_sub, norm_neg] at m
  have b : ‖a (w-x)‖ ≤ K*‖y-x‖*‖y-x‖ := by
    obtain ⟨t, j, q⟩ := along_segment h
    rw [q, map_smul]
    exact (norm_smul_le_of_mem_unitInterval _ j).trans m
  simpa [two_mul] using norm_add_le_of_le (r w h) b

variable {f : E → G}

lemma cubic_bound_on_convex (h : Convex ℝ s)
    (d : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (d' : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (l : LipschitzOnWith K (fderiv ℝ (fderiv ℝ f)) s)
    (sx : x ∈ s) (sy : y ∈ s)
    (cx : fderiv ℝ f x = 0) (cy : fderiv ℝ f y = 0) :
    ‖f y - f x‖ ≤ 2*(K : ℝ)*‖y-x‖^3 :=
  calc
    _ ≤ (2*((K : ℝ)*‖y-x‖*‖y-x‖))*‖y-x‖ :=
      let e := h.segment_subset sx sy
      (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun z i => d z (e i)) (quadratic_bound_on_segment cx cy e d' l)
          (left_mem_segment ..) (right_mem_segment ..)
    _ = _ := by ring

lemma locally_holder_on_criticalSet {A : Set E} (c : ∀ x ∈ A, fderiv ℝ f x = 0)
    (sm : ∀ x ∈ A, ContDiffAt ℝ ∞ f x)
    (x) (hx : x ∈ A) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝[A] x, HolderOnWith K 3 f t := by
  obtain ⟨K, u, n, l⟩ := (((sm x hx).fderiv_right (m := 2) (by norm_cast)).fderiv_right
    (m := 1) (by norm_num)).exists_lipschitzOnWith
  have d : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z :=
    ((sm x hx).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by norm_cast)
  obtain ⟨r, p, h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem n (show {z | ContDiffAt ℝ 2 f z} ∈ 𝓝 x from d))
  refine ⟨2*K, Metric.ball x r ∩ A,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x p)) self_mem_nhdsWithin, ?_⟩
  have g : ∀ z ∈ Metric.ball x r, ContDiffAt ℝ 2 f z := fun _ i => (h i).2
  rintro v ⟨i, j⟩ w ⟨a, b⟩
  have q := cubic_bound_on_convex (convex_ball x r)
    (fun z k => (g z k).differentiableAt (by norm_num))
    (fun z k => ((g z k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (l.mono (h.trans inter_subset_left)) a i (c w b) (c v j)
  have e := ENNReal.ofReal_le_ofReal q
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)] at e
  simpa [edist_dist, dist_eq_norm_sub, ENNReal.rpow_ofNat] using e

theorem dimH_image_le_third_of_fderiv_eq_zero [SecondCountableTopology E]
    {A : Set E}
    (c : ∀ x ∈ A, fderiv ℝ f x = 0)
    (sm : ∀ x ∈ A, ContDiffAt ℝ ∞ f x) :
    dimH (f '' A) ≤ dimH A / 3 :=
  calc
    _ ≤ dimH A / (3 : ℝ≥0) :=
      dimH_image_le_of_locally_holder_on (by norm_num : (0 : ℝ≥0) < 3)
        (locally_holder_on_criticalSet c sm)
    _ = _ := by simp

end OAI.Analysis.CriticalValues
