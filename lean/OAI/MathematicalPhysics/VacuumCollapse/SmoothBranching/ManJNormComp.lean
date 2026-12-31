module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Jet estimates for postcomposition

* `jnorm_comp_sub`: Lipschitz estimate, assuming smoothness to one more order
  near a compact set in the range;
* supporting lemmas on uniform bounds and composition with unbounded shifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ}

theorem jnorm_bound {f : E → F} {s : Set E} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, jnorm k f x ≤ C := by
  have hc : ContinuousOn (jnorm k f) s :=
    fun x hx => (hf x hx).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun x hx => (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)⟩

/-- A composition bound factor when the inner function has jet norm ≤ B. -/
@[expose] def jetFactor (k : ℕ) (B : ℝ) : ℝ := k.factorial * max 1 B ^ k

theorem jetFactor_pos (k : ℕ) (B : ℝ) : 0 < jetFactor k B :=
  mul_pos (by exact_mod_cast k.factorial_pos)
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _)

variable {B : ℝ} {g : F → G} {f : E → F} {x : E}

theorem jnorm_comp_bound
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    (hB : jnorm k f x ≤ B) :
    jnorm k (g ∘ f) x ≤ jetFactor k B * jnorm k g (f x) := by
  refine (jnorm_comp hg hf).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (le_max_left ..)) (max_le_max_left _ hB) _) (Nat.cast_nonneg _))
    (jnorm_nonneg ..)

/-- Variant allowing us to subtract constants in the inner function. -/
theorem jnorm_comp_center {a : F}
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    (hB : jnorm k (fun y => f y - a) x ≤ B) :
    jnorm k (g ∘ f) x ≤ jetFactor k B * jnorm k g (f x) := by
  have hg' : ContDiffAt ℝ k (fun y => g (y + a)) (f x - a) :=
    (by rw [sub_add_cancel]; exact hg : ContDiffAt ℝ k g (f x - a + a)).comp (f x - a) (f := fun y => y + a)
      (contDiffAt_id.add contDiffAt_const)
  have := jnorm_comp_bound (f := fun y => f y - a) hg' (hf.sub contDiffAt_const) hB
  simpa only [Function.comp_def, jnorm_comp_add_right, sub_add_cancel] using this

theorem jnorm_comp_compact {s : Set F} (hs : IsCompact s)
    (hg : ∀ y ∈ s, ContDiffAt ℝ k g y) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : E → F⦄ ⦃x⦄, ContDiffAt ℝ k f x →
      f x ∈ s → jnorm k f x ≤ B → jnorm k (g ∘ f) x ≤ C := by
  obtain ⟨C, hc, h⟩ := jnorm_bound hs hg
  refine ⟨_, mul_pos (jetFactor_pos k B) hc, fun f x hf hs hB => ?_⟩
  exact (jnorm_comp_bound (hg _ hs) hf hB).trans
    (mul_le_mul_of_nonneg_left (h _ hs) (jetFactor_pos k B).le)

/-- Uniform Lipschitz estimate for postcomposition (use `(E := …)`). -/
theorem jnorm_comp_sub [CompleteSpace G] {s : Set F} (hs : IsCompact s)
    (hg : ∀ y ∈ s, ContDiffAt ℝ (k + 1) g y) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f f' : E → F⦄ ⦃x⦄, ContDiffAt ℝ k f x → ContDiffAt ℝ k f' x →
      f x ∈ s → f' x ∈ s → jnorm k f x ≤ B → jnorm k f' x ≤ B →
      jnorm k (g ∘ f - g ∘ f') x ≤ C * jnorm k (f - f') x := by
  obtain ⟨r, hr, hgr⟩ := hs.exists_thickening_subset_open
    (t := {y | ContDiffAt ℝ (k + 1) g y})
    (isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h (by simp))
    (by exact fun y hy => hg y hy)
  have hseg {z a b : F} (hz : z ∈ s) (ha : a ∈ Metric.ball z r) (hb : b ∈ Metric.ball z r) :
      ∀ y ∈ segment ℝ a b, ContDiffAt ℝ (k + 1) g y :=
    fun y hy => hgr (Metric.mem_thickening_iff.mpr
      ⟨z, hz, (convex_ball z r).segment_subset ha hb hy⟩)
  -- Compact set of close pairs; control jets through the divided difference there.
  let t := s ×ˢ s ∩ {p | dist p.2 p.1 ≤ r/2}
  have ht : IsCompact t := (hs.prod hs).inter_right
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const)
  let D := Function.uncurry (segDeriv g)
  have hD (p) (hp : p ∈ t) : ContDiffAt ℝ k D p := by
    have hb : p.2 ∈ Metric.ball p.1 r :=
      lt_of_le_of_lt hp.2 (half_lt_self hr)
    exact (TendsCAt.segDeriv (l := pure ()) (x := p) (m := k)
      contDiffAt_fst.tendsCAt contDiffAt_snd.tendsCAt
      (fun y hy => (hseg hp.1.1 (Metric.mem_ball_self hr) hb y hy).tendsCAt)
      le_rfl (by simp)).contDiffAt
  obtain ⟨C, hc, hC⟩ := jnorm_comp_compact (E := E) ht hD B
  have hg' (y) (hy : y ∈ s) := (hg y hy).of_le (le_self_add (a := (k : WithTop ℕ∞)))
  obtain ⟨M, hm, hM⟩ := jnorm_comp_compact (E := E) hs hg' B
  refine ⟨max (2^k * C) ((M+M)/(r/2)), by positivity, fun f f' x hf hf' hs hs' hb hb' => ?_⟩
  by_cases h : dist (f x) (f' x) ≤ r/2
  · let p y := (f' y, f y)
    have hp : p x ∈ t := ⟨⟨hs', hs⟩, h⟩
    have hp' : ContDiffAt ℝ k p x := hf'.prodMk hf
    have hpb : jnorm k p x ≤ B :=
      (jnorm_prodMk hf' hf).le.trans (max_le hb' hb)
    have he : g ∘ f - g ∘ f' =ᶠ[𝓝 x] fun y => (D ∘ p) y ((f - f') y) := by
      have hh : f x ∈ Metric.ball (f' x) r := h.trans_lt (half_lt_self hr)
      filter_upwards [hf.continuousAt (Metric.isOpen_ball.mem_nhds hh),
        hf'.continuousAt (Metric.ball_mem_nhds _ hr)] with y hy hy'
      exact (segDeriv_apply_sub (fun z hz => (hseg hs' hy' hy z hz).of_le le_add_self)).symm
    rw [jnorm_congr he]
    refine (jnorm_clm_apply ((hD _ hp).comp x hp') (hf.sub hf')).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hC hp' hp hpb) (by positivity)).trans (le_max_left ..))
      (jnorm_nonneg ..)
  · refine (jnorm_sub ((hg' _ hs).comp x hf) ((hg' _ hs').comp x hf')).trans ?_
    refine (add_le_add (hM hf hs hb) (hM hf' hs' hb')).trans ?_
    have he : r/2 ≤ jnorm k (f - f') x := by
      rw [dist_eq_norm] at h
      exact (le_of_not_ge h).trans (norm_le_jnorm k (f - f') x)
    calc
      _ = ((M+M)/(r/2)) * (r/2) := (div_mul_cancel₀ _ (half_pos hr).ne').symm
      _ ≤ _ := mul_le_mul (le_max_right ..) he (half_pos hr).le (by positivity)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
