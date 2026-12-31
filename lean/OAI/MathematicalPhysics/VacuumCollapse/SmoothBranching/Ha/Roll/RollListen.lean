module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale readings

We read an average of the 11 component over a small patch during a cycle.
This file records the reading properties independently of Einstein equations
or gauge conditions. See `Roll` for the pulse definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

open SmoothBranching.Extensions
open scoped RealArith
open EAlg

variable (r : Roll)

/-- A closed set sufficient to compute the reading. Absolute spacetime. -/
def port (j : ℤ) : Set (V 4) :=
  {x | x 0 - j * r.T ∈ Icc (r.eighth 1) (r.eighth 3) ∧ rad (sp x) ≤ 1 / 16}

/-- Continuity needed on the port to make reading linear. -/
def Audible (u : Ground (Ten ℝ)) (j : ℤ) : Prop :=
  ∀ x ∈ r.port j, ContinuousAt u.uncurry x

lemma isClosed_port (j : ℤ) : IsClosed (r.port j) :=
  (isClosed_Icc.preimage ((continuous_apply 0).sub continuous_const)).inter
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)

lemma slot_dot (u : Ten ℝ) : slot ⬝ᵥ u = u (ix 1 1) := by
  rw [slot, single_dotProduct, one_mul]

lemma recv_dot (t : ℝ) (x : V 3) (u : Ten ℝ) :
    r.recv t x ⬝ᵥ u = r.sense t * kernel x * u (ix 1 1) := by
  rw [recv, smul_dotProduct, slot_dot, smul_eq_mul]

lemma isCompact_port (j : ℤ) : IsCompact (r.port j) := by
  apply ((isCompact_Icc (a := r.eighth 1) (b := r.eighth 3)).prod
    (isCompact_rad_le (n := 3) (1 / 16)) |>.image
      (show Continuous (fun p : ℝ × V 3 => tx (j * r.T + p.1) p.2) from ?_)
    ).of_isClosed_subset (r.isClosed_port j)
  · intro x hx
    exact ⟨(x 0 - j * r.T, sp x), hx, by simp⟩
  · exact (continuous_const.add continuous_fst).tx continuous_snd

lemma deriv_step_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ deriv (step a b) t := by
  rw [deriv_step]
  exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_nonneg.mpr hab.le)

lemma kernel_nonneg (x : V 3) : 0 ≤ kernel x := by
  simp only [kernel, PDE.periodize, bump]
  exact Finset.prod_nonneg fun _ _ => deriv_step_nonneg (by rarith) _

lemma integral_kernel_cube : ∫ x in cube, kernel x = 1 := by
  simpa [cube, Metric.closedBall] using integral_kernel

lemma audible_const (z : Ten ℝ) (j : ℤ) : r.Audible (fun _ _ => z) j :=
  fun _ _ => continuousAt_const

lemma listen_smul (c : ℝ) (u : Ground (Ten ℝ)) (j : ℤ) :
    r.listen (c • u) j = c * r.listen u j := by
  simp only [listen, sample, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
    integral_const_mul]

lemma listen_zero (j : ℤ) : r.listen 0 j = 0 := by
  simp [listen, sample]

variable {r : Roll}
variable {u v : Ground (Ten ℝ)} {j : ℤ}

lemma Audible.sub (hu : r.Audible u j) (hv : r.Audible v j) :
    r.Audible (u - v) j :=
  fun x hx => (hu x hx).sub (hv x hx)

lemma Audible.add (hu : r.Audible u j) (hv : r.Audible v j) :
    r.Audible (u + v) j :=
  fun x hx => (hu x hx).add (hv x hx)

namespace Valid
variable (h : r.Valid)
include h

lemma sense_nonneg (t : ℝ) : 0 ≤ r.sense t := deriv_step_nonneg h.hear_gap _

lemma integral_sense_first (j : ℤ) :
    ∫ t in first r.span (r.last j), r.sense t = 1 :=
  h.integral_sense j ⟨le_rfl, by rarith [h.span_pos]⟩

lemma period_first {t : ℝ} (ht : t ∈ first r.span (r.last j)) :
    cycle r.T t = j := by
  exact (cycle_eq_iff h.pos).mpr
    ⟨by rarith [ht.1, h.last_start j, h.span_le],
      by rarith [ht.2, h.last_start j, h.span_pos]⟩

lemma mem_port {t : ℝ} (ht : t ∈ first r.span (r.last j))
    {x : V 3} (hx : x ∈ cube) (hne : r.recv t x ≠ 0) :
    tx t x ∈ r.port j := by
  have hp := mem_step h.hear_gap (t := phase r.T t) (sense_ne hne)
  rw [phase, h.period_first ht] at hp
  rw [port, mem_ofPred, tx_zero, sp_tx]
  exact ⟨hp, recv_radius hx hne⟩

lemma period_port {x : V 4} (hx : x ∈ r.port j) : cycle r.T (x 0) = j := by
  obtain ⟨⟨h₁, h₂⟩, _⟩ := hx
  unfold eighth at h₁ h₂
  exact (cycle_eq_iff h.pos).mpr
    ⟨by rarith [h₁, h.span_le, h.span_pos], by rarith [h₂, h.span_pos]⟩

lemma trail_port (b : ℤ → ℝ) {x : V 4} (hx : x ∈ r.port j) :
    r.trail b (x 0) = b (j - 1) := by
  simp only [trail, cycleGlue, phase, h.period_port hx,
    h.rise_zero (hx.1.2.trans (h.eighth_mono (by rarith)).le), zero_mul, add_zero]

lemma listen_congr (he : EqOn u.uncurry v.uncurry (r.port j)) :
    r.listen u j = r.listen v j := by
  unfold listen sample
  refine setIntegral_congr_fun measurableSet_Icc fun t ht =>
    setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  dsimp only
  by_cases hn : r.recv t x = 0
  · rw [hn, zero_dotProduct, zero_dotProduct]
  have eq := he (h.mem_port ht hx hn)
  rw [Ground.uncurry_tx, Ground.uncurry_tx] at eq
  rw [eq]

lemma listen_const (z : Ten ℝ) (j : ℤ) : r.listen (fun _ _ => z) j = z (ix 1 1) := by
  simp only [listen, sample, recv_dot, integral_mul_const, integral_const_mul,
    integral_kernel_cube, mul_one, h.integral_sense_first, one_mul]

lemma listen_bound {C : ℝ} (hu : ∀ x ∈ r.port j, ‖u.uncurry x‖ ≤ C) :
    |r.listen u j| ≤ C := by
  have hport : tx (j * r.T + r.eighth 1) 0 ∈ r.port j := by
    rw [port, mem_ofPred, tx_zero, sp_tx, add_sub_cancel_left, rad_zero]
    exact ⟨⟨le_rfl, h.hear_gap.le⟩, by rarith⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu _ hport)
  rw [← Real.norm_eq_abs]
  unfold listen sample
  have hs : IsCompact (first r.span (r.last j)) := isCompact_Icc
  have hc : IsCompact cube := isCompact_closedBall _ _
  refine (norm_integral_le_of_norm_le
    (g := fun t => r.sense t * C)
    ((h.smooth_sense.continuous.mul continuous_const).continuousOn.integrableOn_compact hs)
    ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine (norm_integral_le_of_norm_le
      (g := fun x => r.sense t * kernel x * C)
      (((continuous_const.mul smooth_kernel.continuous).mul continuous_const)
        |>.continuousOn.integrableOn_compact hc) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      have hn := mul_nonneg (h.sense_nonneg t) (kernel_nonneg x)
      by_cases hz : r.recv t x = 0
      · rw [hz, zero_dotProduct, norm_zero]; exact mul_nonneg hn hC
      have hb := hu _ (h.mem_port ht hx hz)
      rw [Ground.uncurry_tx] at hb
      rw [recv_dot, norm_mul, Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans hb) hn
    · rw [integral_mul_const, integral_const_mul, integral_kernel_cube, mul_one]
  · rw [integral_mul_const, h.integral_sense_first, one_mul]

lemma integrableOn (hu : r.Audible u j) :
    IntegrableOn (fun p : ℝ × V 3 => r.recv p.1 p.2 ⬝ᵥ u p.1 p.2)
      (first r.span (r.last j) ×ˢ cube) (volume.prod volume) := by
  have hs : IsCompact (first r.span (r.last j) ×ˢ cube) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  refine ContinuousOn.integrableOn_compact hs ?_
  rintro ⟨t,x⟩ hx
  have htx : Continuous (fun p : ℝ × V 3 => tx p.1 p.2) :=
    continuous_fst.tx continuous_snd
  by_cases hp : tx t x ∈ r.port j
  · apply ContinuousAt.continuousWithinAt
    simp only [recv_dot]
    refine ((h.smooth_sense.continuous.comp continuous_fst).continuousAt.mul
      (smooth_kernel.continuous.comp continuous_snd).continuousAt).mul ?_
    have hcu := (hu (tx t x) hp).comp (x := (t,x)) htx.continuousAt
    simpa only [Function.comp_def, Ground.uncurry_tx] using
      (continuous_apply (ix 1 1)).continuousAt.comp hcu
  · refine continuousWithinAt_const (b := (0 : ℝ)) |>.congr_of_eventuallyEq_of_mem ?_ hx
    have he : ∀ᶠ p : ℝ × V 3 in 𝓝 (t,x), tx p.1 p.2 ∉ r.port j :=
      htx.continuousAt (x := (t,x)) ((r.isClosed_port j).isOpen_compl.mem_nhds hp)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hn hp'
    have hz : r.recv p.1 p.2 = 0 :=
      not_not.mp fun hh => hn (h.mem_port hp'.1 hp'.2 hh)
    rw [hz, zero_dotProduct]

lemma listen_eq (hu : r.Audible u j) :
    r.listen u j =
      ∫ p in first r.span (r.last j) ×ˢ cube, r.recv p.1 p.2 ⬝ᵥ u p.1 p.2 ∂(volume.prod volume) :=
  (setIntegral_prod _ (h.integrableOn hu)).symm

lemma listen_sub (hu : r.Audible u j) (hv : r.Audible v j) :
    r.listen (u - v) j = r.listen u j - r.listen v j := by
  rw [h.listen_eq (hu.sub hv), h.listen_eq hu, h.listen_eq hv]
  simp only [Pi.sub_apply, dotProduct_sub]
  exact integral_sub (h.integrableOn hu) (h.integrableOn hv)

lemma listen_add (hu : r.Audible u j) (hv : r.Audible v j) :
    r.listen (u + v) j = r.listen u j + r.listen v j := by
  rw [← sub_eq_iff_eq_add, ← h.listen_sub (hu.add hv) hv, add_sub_cancel_right]

lemma listen_sub_bound (hu : r.Audible u j) (hv : r.Audible v j) {C : ℝ}
    (he : ∀ x ∈ r.port j, ‖u.uncurry x - v.uncurry x‖ ≤ C) :
    |r.listen u j - r.listen v j| ≤ C := by
  rw [← h.listen_sub hu hv]
  exact h.listen_bound he

lemma listen_remove (hu : r.Audible u j) (b : ℤ → ℝ) :
    r.listen (fun t x => u t x - r.trail b t • slot) j =
      r.listen u j - b (j - 1) := by
  have he := h.listen_sub hu (r.audible_const (b (j - 1) • slot) _)
  rw [h.listen_const] at he
  simp only [Pi.smul_apply, slot, Pi.single_eq_same, smul_eq_mul, mul_one] at he
  refine (h.listen_congr ?_).trans he
  intro x hx
  simp only [Ground.uncurry_apply, h.trail_port b hx, Pi.sub_apply, slot]

lemma listen_adjust (hu : r.Audible u j) :
    r.listen (r.adjust u) j = r.listen u j - r.listen u (j - 1) :=
  h.listen_remove hu _

lemma listen_shift (u : Ground (Ten ℝ)) (j k : ℤ) :
    r.listen u (j + k) = r.listen (fun t => u (t + k * r.T)) j := by
  have he : (· + k * r.T) ⁻¹' first r.span (r.last (j + k)) = first r.span (r.last j) := by
    simp only [first, h.last_start, Int.cast_add, preimage_add_const_Icc]
    exact congrArg₂ Icc (by rarith) (by rarith)
  have hp (t : ℝ) : r.recv (t + k * r.T) = r.recv t := by
    rw [← zsmul_eq_mul]
    exact h.recv_periodic.zsmul k t
  simp only [listen, sample]
  rw [← (measurePreserving_add_right volume ((k : ℝ) * r.T)).setIntegral_preimage_emb
    ((Homeomorph.addRight _).measurableEmbedding), he]
  simp_rw [hp]

lemma listen_periodic (hu : Function.Periodic u r.T) (i j : ℤ) :
    r.listen u i = r.listen u j := by
  have e : (fun t => u (t + ((i - j : ℤ) : ℝ) * r.T)) = u := by
    rw [← zsmul_eq_mul]
    exact funext (hu.zsmul (i - j))
  exact (congrArg (r.listen u) (add_sub_cancel j i).symm).trans
    ((h.listen_shift u j (i - j)).trans (congrArg (fun v => r.listen v j) e))

/-! ## Adjustment size

The scale pure-gauge term can be estimated in terms of two readings only.
For the purpose of estimating relative to a constant pure-scale field, allow
comparison to a nonzero constant `z`.
-/

lemma phase_open (t : ℝ) :
    phase r.T t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8) :=
  ⟨by rarith [(phase_mem h.pos t).1, h.span_pos],
    by rarith [(phase_mem h.pos t).2, h.span_pos]⟩

lemma jnorm_trail_phase (k : ℕ) (b : ℤ → ℝ) (j : ℤ) {t : ℝ}
    (ht : t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) (z : ℝ) :
    jnorm k (fun s => r.trail b s - z) (j * r.T + t) ≤
      |b (j - 1) - z| + |b j - b (j - 1)| * jnorm k r.rise t := by
  let p := b (j - 1) - z
  let q := b j - b (j - 1)
  have he : (fun s => r.trail b (j * r.T + s) - z) =ᶠ[𝓝 t] fun s => p + q • r.rise s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [h.trail_eq b j hs, smul_eq_mul]
    unfold p q
    rarith
  have hs : ContDiffAt ℝ (k : ℕ∞ω) r.rise t :=
    r.smooth_rise.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  calc
    _ = jnorm k (fun s => p + q • r.rise s) t :=
      (jnorm_comp_add_left k (fun s => r.trail b s - z) (j * r.T) t).symm.trans
        (jnorm_congr he)
    _ ≤ jnorm k (fun _ => p) t + jnorm k (fun s => q • r.rise s) t :=
      jnorm_fun_add contDiffAt_const (contDiffAt_const.fun_smul hs)
    _ = |p| + |q| * jnorm k r.rise t :=
      congrArg₂ (· + ·) (jnorm_const k p t) (jnorm_fun_const_smul q hs)

lemma jnorm_trail (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (b : ℤ → ℝ) (t z d : ℝ),
      |b (cycle r.T t - 1) - z| ≤ d → |b (cycle r.T t) - z| ≤ d →
      jnorm k (fun s => r.trail b s - z) t ≤ C * d := by
  have hs := r.smooth_rise.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := r.T)).bddAbove_image
    hs.continuous_jnorm.continuousOn
  have hM' : 0 ≤ M := (jnorm_nonneg k r.rise 0).trans
    (hM (mem_image_of_mem _ ⟨le_rfl, h.pos.le⟩))
  refine ⟨1 + 2 * M, by rarith [hM'], ?_⟩
  intro b t z d h₁ h₂
  have hq : |b (cycle r.T t) - b (cycle r.T t - 1)| ≤ 2 * d :=
    (abs_sub_le _ z _).trans (by rw [abs_sub_comm z]; rarith [h₁,h₂])
  have hp := hM (mem_image_of_mem _ (Ico_subset_Icc_self (phase_mem h.pos t)))
  rw [← cycle_add_phase r.T t]
  exact (h.jnorm_trail_phase k b _ (h.phase_open t) z).trans
    ((add_le_add h₁ (mul_le_mul hq hp (jnorm_nonneg ..)
      ((abs_nonneg _).trans hq))).trans_eq (by rarith))

lemma smooth_adjust_offset (u : Ground (Ten ℝ)) :
    ContDiff ℝ ∞ (u.uncurry - (r.adjust u).uncurry) := by
  have he : u.uncurry - (r.adjust u).uncurry =
      fun x => r.trail (r.listen u) (x 0) • slot :=
    funext fun _ => sub_sub_cancel _ _
  rw [he]
  exact ((h.smooth_trail _).comp (contDiff_apply ℝ ℝ 0)).smul contDiff_const

lemma jnorm_adjust (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (u : Ground (Ten ℝ)) (x : V 4) (z d : ℝ),
      |r.listen u (cycle r.T (x 0) - 1) - z| ≤ d →
      |r.listen u (cycle r.T (x 0)) - z| ≤ d →
      jnorm k (fun y => u.uncurry y - (r.adjust u).uncurry y - z • slot) x ≤ C * d := by
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hπ : max 1 ‖π‖ = 1 :=
    max_eq_left (π.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]; exact norm_le_pi_norm x 0)
  have hs : ‖slot‖ = 1 := by rw [slot, Pi.norm_single, norm_one]
  obtain ⟨C,hC,htr⟩ := h.jnorm_trail k
  refine ⟨C,hC, ?_⟩
  intro u x z d h₁ h₂
  let a := fun t => r.trail (r.listen u) t - z
  have he : (fun y => u.uncurry y - (r.adjust u).uncurry y - z • slot) =
      fun y => a (π y) • slot := by
    funext y
    simp only [adjust, Ground.uncurry_apply, sub_sub_cancel, a, sub_smul]
    rfl
  have ha : ContDiff ℝ (k : ℕ∞ω) a :=
    ((h.smooth_trail _).sub contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [he]
  calc
    _ ≤ ‖slot‖ * jnorm k (fun y => a (π y)) x :=
      jnorm_smul_const ((ha.comp π.contDiff).contDiffAt) slot
    _ ≤ max 1 ‖π‖ ^ k * jnorm k a (π x) := by
      rw [hs, one_mul]
      exact jnorm_comp_clm π ha.contDiffAt
    _ ≤ C * d := by
      rw [hπ, one_pow, one_mul]
      exact htr _ (x 0) _ _ h₁ h₂

lemma adjust_const_scale (c : ℝ) : r.adjust (fun _ _ => c • slot) = 0 := by
  funext t x
  simp only [adjust, trail, cycleGlue, h.listen_const, Pi.smul_apply, slot,
    Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero, Pi.zero_apply]

lemma adjust_add (hu : ∀ i, r.Audible u i) (hv : ∀ i, r.Audible v i) :
    r.adjust (u + v) = r.adjust u + r.adjust v := by
  funext t x
  have he : r.trail (r.listen (u + v)) t =
      r.trail (r.listen u) t + r.trail (r.listen v) t := by
    simp only [trail, cycleGlue, h.listen_add (hu _) (hv _)]
    rarith
  simp only [adjust, Pi.add_apply, he, add_smul, add_sub_add_comm]

end Valid

lemma adjust_smul (r : Roll) (c : ℝ) (u : Ground (Ten ℝ)) :
    r.adjust (c • u) = c • r.adjust u := by
  funext t x
  have he : r.trail (r.listen (c • u)) t = c * r.trail (r.listen u) t := by
    simp only [trail, cycleGlue, listen_smul]
    rarith
  simp only [adjust, Pi.smul_apply, he, mul_smul, smul_sub]

variable (r : Roll)

theorem exists_adjustLinear :
    ∃ L : Ground (Ten ℝ) →ₗ[ℝ] Ground (Ten ℝ),
      r.Valid → ∀ v, (∀ i, r.Audible v i) → L v = r.adjust v := by
  by_cases h : r.Valid
  swap
  · exact ⟨0, fun hv => (h hv).elim⟩
  let p : Submodule ℝ (Ground (Ten ℝ)) := {
    carrier := {v | ∀ i, r.Audible v i}
    add_mem' := fun hf hg i => (hf i).add (hg i)
    zero_mem' := fun i => r.audible_const 0 i
    smul_mem' := fun c _ hf i x hx => (hf i x hx).const_smul c
  }
  let f : p →ₗ[ℝ] Ground (Ten ℝ) := {
    toFun := fun v => r.adjust v.val
    map_add' := fun v w => h.adjust_add v.property w.property
    map_smul' := fun c v => r.adjust_smul c v.val
  }
  obtain ⟨g,hg⟩ := f.exists_extend
  exact ⟨g, fun _ v hv => DFunLike.congr_fun hg ⟨v,hv⟩⟩

/-- A total linear extension, with no properties asserted on the exceptional inputs. -/
noncomputable def adjustLinear : Ground (Ten ℝ) →ₗ[ℝ] Ground (Ten ℝ) :=
  r.exists_adjustLinear.choose

lemma Valid.adjustLinear_eq {r : Roll} (h : r.Valid) (hu : ∀ i, r.Audible u i) :
    r.adjustLinear u = r.adjust u :=
  r.exists_adjustLinear.choose_spec h u hu

/-! ## Periodic scenes -/

namespace Valid
variable {r : Roll} (h : r.Valid)
include h

lemma bias_periodic {δ : ℤ → ℝ} (hδ : Function.Periodic δ 1) :
    Function.Periodic (r.bias δ) (r.reps : ℤ) := by
  intro n
  have hl (j : ℤ) : r.last (j + 1) = r.last j + r.reps := by
    unfold last
    rw [add_mul (j + 1) 1, one_mul, add_sub_right_comm]
  have hp : (r.reps : ℤ) ≠ 0 := by exact_mod_cast h.reps_pos.ne'
  have he := Int.add_mul_ediv_right n 1 hp
  rw [one_mul] at he
  simp only [bias, he, hl, add_left_inj, hδ _]

lemma reps_eq {s : Setup} (hs : s.span = r.span) :
    s.reps r.T = r.reps := by
  have hz : r.T / s.span = r.reps :=
    (div_eq_iff (hs.trans_ne h.span_pos.ne')).mpr (by rw [hs, h.reps_span])
  rw [Setup.reps, hz, Nat.floor_natCast]

lemma periodic {s : Setup} (hs : s.span = r.span) (hp : s.Periodic r.T)
    {δ : ℤ → ℝ} (hδ : Function.Periodic δ 1) :
    (r.scene s δ).Periodic r.T := by
  refine ⟨hp, fun _ => rfl, fun _ => rfl, h.recv_periodic, h.send_periodic, ?_,
    fun _ => rfl, fun _ _ _ => rfl⟩
  change Function.Periodic _ (s.reps r.T : ℤ)
  rw [h.reps_eq hs]
  exact h.bias_periodic hδ

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll
