module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Two-ended weight

Final weights for use with a core are pure power near the puncture
and constant near infinity. Those with the same exponent are
interchangeable by smooth multipliers on the uniformly local spaces.
A particular family, the ramps, allows us to vary the position and
length of the transition zone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Cyl _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology FastInstances

structure Final (Ω : Weight) (σ : ℝ) : Prop where
  proper : Ω.Proper
  pos : 0 < σ
  left : ∀ᶠ t in atBot, Ω.slope t = σ
  right : ∀ᶠ t in atTop, Ω.log t = 0 ∧ Ω.slope t = 0

variable {Ω Ω' : Weight} {σ : ℝ} {n k : ℕ}

private theorem linear_left (hp : Ω.Proper) (hs : ∀ᶠ t in atBot, Ω.slope t = σ) :
    ∃ b, ∀ᶠ t in atBot, Ω.log t = b + σ * t := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp hs
  refine ⟨Ω.log a - σ * a, (eventually_le_atBot a).mono fun t ht => ?_⟩
  have c := hp.smooth.continuous
  have he : Ω.log a = Ω.log t + ∫ s in t..a, Ω.slope s := by
    rw [Weight.log, Weight.log, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]

  have haa : Set.EqOn Ω.slope (fun _ => σ) (Set.uIcc t a) := by
    rw [uIcc_of_le ht]
    exact fun s h => ha s h.2
  rw [he, intervalIntegral.integral_congr haa, intervalIntegral.integral_const, smul_eq_mul]
  ring

namespace Final

variable (h : Ω.Final σ)
include h

theorem slide (a : ℝ) : (Ω.slide a).Final σ where
  proper := h.proper.slide a
  pos := h.pos
  left := ((tendsto_atBot_add_const_left atBot a tendsto_id).eventually h.left)
  right := by
    filter_upwards [(tendsto_atTop_add_const_left atTop a tendsto_id).eventually h.right] with t ht
    rw [h.proper.slide_log]
    exact ht

theorem roll (i : ℤ) : (Ω.roll i).Final σ := h.slide _

theorem log_left : ∃ b, ∀ᶠ t in atBot, Ω.log t = b + σ * t :=
  linear_left h.proper h.left

theorem power : ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ x, x ≠ 0 → rad x ≤ r → Ω x = c * rad x ^ σ := by
  obtain ⟨b,hb⟩ := h.log_left
  obtain ⟨t,ht⟩ := eventually_atBot.mp hb
  refine ⟨Real.exp b, Real.exp t, Real.exp_pos _, Real.exp_pos _, fun x hx hxt => ?_⟩
  have hr := rad_pos_iff.mpr hx
  rw [val_of_ne _ hx, ht _ ((Real.log_le_iff_le_exp hr).mpr hxt), Real.exp_add,
    Real.rpow_def_of_pos hr, mul_comm σ]

theorem log_nonpos (t : ℝ) : Ω.log t ≤ 0 :=
  let ⟨_,ht,hr⟩ := ((eventually_ge_atTop t).and h.right).exists
  (h.proper.monotone_log ht).trans_eq hr.1

theorem le_one (x) : Ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [val_of_ne _ hx, Real.exp_le_one_iff]
  exact h.log_nonpos _

theorem at_zero : Tendsto Ω.val (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨c,r,_,hr,hc⟩ := h.power
  have hrad : Tendsto (rad (n := 4)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, rad_zero] using (continuous_rad.continuousAt (x := (0 : V 4))).continuousWithinAt
  have ht := (hrad.rpow_const (Or.inr h.pos.le)).const_mul c
  rw [Real.zero_rpow h.pos.ne', mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hrad.eventually (ge_mem_nhds hr), self_mem_nhdsWithin] with x hx hx0
  exact (hc x hx0 hx).symm

theorem end_value : ∃ R > 0, ∀ x, R ≤ rad x → Ω x = 1 ∧ Ω.omega x = 0 := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h.right
  refine ⟨Real.exp t, Real.exp_pos _, fun x hx => ?_⟩
  have hr := (Real.exp_pos _).trans_le hx
  obtain ⟨hval,hgrad⟩ := ht _ ((Real.le_log_iff_exp_le hr).mpr hx)
  rw [val_of_ne _ (rad_pos_iff.mp hr), hval, Real.exp_zero, omega, hgrad, zero_smul]
  exact ⟨rfl,rfl⟩

end Final

private theorem le_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  (WithTop.coe_natCast (α := ℕ∞) k).ge.trans (WithTop.coe_le_coe.mpr le_top)

theorem Control.capped {C} (h : Ω.Control k C) (hl : ∀ x, Ω x ≤ 1) :
    cdGauge k (puncture Ω.val) C := by
  have hC : 0 ≤ C := zero_le_one.trans h.one_le
  refine ⟨isCd_puncture (fun _ hx => (h.proper.smooth_val hx).of_le (le_inf _)),
    hC, fun {x} hx => ?_⟩
  rw [cnorm_congr (puncture_ev _ hx)]
  exact (h.cnorm_val hx).trans (mul_le_of_le_one_right hC (hl _))

theorem Final.cd (h : Ω.Final σ) (k) : (cdGauge k).mem (puncture Ω.val) :=
  (h.proper.control k).imp fun _ hc => hc.capped h.le_one

/-! ### Weight comparisons -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a cylinder regularity argument it suffices to establish boundedness
at the two ends. -/
theorem cd_of_ends {f : V n → E} (hf : IsCd k f)
    (hl : ∃ a C, ∀ x, x ≠ 0 → ell x < a → cnorm k f x ≤ C)
    (hr : ∃ b C, ∀ x, x ≠ 0 → b < ell x → cnorm k f x ≤ C) :
    (cdGauge k).mem f := by
  obtain ⟨a,A,hA⟩ := hl
  obtain ⟨b,B,hB⟩ := hr
  obtain ⟨M,hM,hm⟩ := hf.bdd_cnorm (isCompact_band a b) (fun h => h.1 rfl)
  refine ⟨max (max A B) M,hf,hM.trans (le_max_right ..), fun {x} hx => ?_⟩
  rcases lt_or_ge (ell x) a with h|h
  · exact ((hA x hx h).trans (le_max_left ..)).trans (le_max_left ..)
  rcases lt_or_ge b (ell x) with h'|h'
  · exact ((hB x hx h').trans (le_max_right ..)).trans (le_max_left ..)
  exact (hm x ⟨hx,h,h'⟩).trans (le_max_right ..)

/-- Ratio of final weights with the same exponent. -/
theorem Final.ratio_cd (h : Ω.Final σ) (h' : Ω'.Final σ) (k) :
    (cdGauge k).mem (puncture (Ω.eval (n := n) / Ω'.eval)) := by
  have he {x : V n} (hx : x ≠ 0) {c : ℝ}
      (hc : ∀ᶠ t in 𝓝 (ell x), Ω.log t - Ω'.log t = c) :
      cnorm k (puncture (Ω.eval / Ω'.eval)) x ≤ ‖Real.exp c‖ := by
    have ct : ContinuousAt ell x :=
      continuous_rad.continuousAt.log (rad_pos_iff.mpr hx).ne'
    have eq : puncture (Ω.eval / Ω'.eval) =ᶠ[𝓝 x] fun _ => Real.exp c := by
      filter_upwards [ct.eventually hc, eventually_ne_nhds hx] with y he hy
      rw [puncture_eq _ hy, Pi.div_apply, eval_of_ne _ hy, eval_of_ne _ hy, ← Real.exp_sub]
      exact congrArg _ he
    rw [cnorm_congr eq, cnorm, jnorm_const]
  apply cd_of_ends (isCd_puncture fun _ hx =>
    ((h.proper.smooth_eval hx).div (h'.proper.smooth_eval hx) (Ω'.eval_pos _).ne').of_le (le_inf _))
  · obtain ⟨b,hb⟩ := h.log_left
    obtain ⟨b',hb'⟩ := h'.log_left
    obtain ⟨a,ha⟩ := eventually_atBot.mp (hb.and hb')
    refine ⟨a,_,fun x hx hl => he hx (c := b-b') ?_⟩
    filter_upwards [ge_mem_nhds hl] with t ht
    rw [(ha t ht).1,(ha t ht).2, add_sub_add_right_eq_sub]
  · obtain ⟨a,ha⟩ := eventually_atTop.mp (h.right.and h'.right)
    refine ⟨a,_,fun x hx hl => he hx (c := 0) ?_⟩
    filter_upwards [le_mem_nhds hl] with t ht
    rw [(ha t ht).1.1,(ha t ht).2.1, sub_self]

variable {f : V n → E} {u : V n → ℝ}

theorem cdGauge_smul {C r : ℝ} (hu : cdGauge k (puncture u) C)
    (hf : cdGauge k f r) :
    cdGauge k (u • f) (2 ^ k * C * r) := by
  have he : u • f = puncture u • f := by
    funext x
    by_cases hx : x = 0
    · simp [hx,hf.1.at_zero]
    rw [Pi.smul_apply', Pi.smul_apply', puncture_eq _ hx]
  rw [he]
  exact CdBall.smul hu hf

theorem cd_mem_smul (hu : (cdGauge k).mem (puncture u)) (hf : (cdGauge k).mem f) :
    (cdGauge k).mem (u • f) :=
  let ⟨_,hu⟩ := hu
  let ⟨_,hf⟩ := hf
  ⟨_,cdGauge_smul hu hf⟩

theorem Final.smul (h : Ω.Final σ) {g : V 4 → E} (hf : (cdGauge k).mem g) :
    (cdGauge k).mem (Ω.val • g) := cd_mem_smul (h.cd _) hf

theorem Final.smul_cost (h : Ω.Final σ) (k : ℕ) :
    ∃ C > 0, ∀ (g : V 4 → E) r, cdGauge k g r → cdGauge k (Ω.val • g) (C*r) := by
  obtain ⟨C,hC⟩ := h.proper.control k
  have : 0 < C := zero_lt_one.trans_le hC.one_le
  exact ⟨2^k*C, by positivity, fun _ _ => cdGauge_smul (hC.capped h.le_one)⟩

theorem Final.smul_ratio (h : Ω.Final σ) (h' : Ω'.Final σ) {g : V 4 → E}
    (hf : (cdGauge k).mem g) : (cdGauge k).mem ((Ω.val / Ω'.val) • g) :=
  cd_mem_smul (h.ratio_cd h' _) hf

@[simp] theorem val_smul_div (Ω Ω' : Weight) (g : V 4 → E) :
    Ω.val • ((Ω'.val / Ω.val) • g) = Ω'.val • g := by
  funext x
  rw [Pi.smul_apply', Pi.smul_apply', Pi.div_apply, smul_smul,
    mul_div_cancel₀ _ (Ω.pos _).ne', Pi.smul_apply']

@[simp] theorem inv_val_smul (Ω : Weight) (g : V 4 → E) :
    Ω.val⁻¹ • (Ω.val • g) = g := funext fun _ => inv_smul_smul₀ (Ω.pos _).ne' _

@[simp] theorem val_inv_smul (Ω : Weight) (g : V 4 → E) :
    Ω.val • (Ω.val⁻¹ • g) = g := funext fun _ => smul_inv_smul₀ (Ω.pos _).ne' _

theorem val_smul_injective (Ω : Weight) :
    Function.Injective (fun g : V 4 → E => Ω.val • g) :=
  Function.LeftInverse.injective (inv_val_smul Ω)

/-! ### Ramp weights -/

/-- Transition across the interval `[p-d,p]` of log radius. -/
def ramp (σ p d : ℝ) : Weight :=
  let f := fun t => σ * Real.smoothTransition ((p-t)/d)
  ⟨f, -∫ s in (0:ℝ)..p, f s⟩

theorem ramp_slope (σ p d t : ℝ) :
    (ramp σ p d).slope t = σ * Real.smoothTransition ((p-t)/d) := rfl

attribute [irreducible] ramp

variable {p d : ℝ}

theorem ramp_range (hσ : 0 ≤ σ) (t) : (ramp σ p d).slope t ∈ Icc 0 σ :=
  (ramp_slope ..).symm ▸ (show _ * _ ∈ Icc 0 σ from
    ⟨mul_nonneg hσ (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hσ (Real.smoothTransition.le_one _)⟩)

theorem ramp_left (hd : 0 < d) {t : ℝ} (ht : t ≤ p-d) : (ramp σ p d).slope t = σ := by
  rw [ramp_slope, Real.smoothTransition.one_of_one_le, mul_one]
  exact (le_div_iff₀ hd).mpr (by linarith)

theorem ramp_right (hd : 0 < d) {t : ℝ} (ht : p ≤ t) : (ramp σ p d).slope t = 0 := by
  rw [ramp_slope, Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le

open Real

private theorem ramp_smooth : ContDiff ℝ ∞ (ramp σ p d).slope := by
  unfold ramp
  exact contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _))

theorem ramp_log (hd : 0 < d) {t : ℝ} (ht : p ≤ t) : (ramp σ p d).log t = 0 := by
  let f := (ramp σ p d).slope
  have c : Continuous f := ramp_smooth.continuous
  rw [Weight.log, ← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ p) (c.intervalIntegrable _ _)]
  have he : Set.EqOn f (fun _ => 0) (Set.uIcc p t) := by
    rw [uIcc_of_le ht]
    exact fun s h => ramp_right hd h.1
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero, add_zero]
  unfold f ramp
  exact neg_add_cancel _

private theorem st_smooth (k : ℕ) : ContDiff ℝ k smoothTransition :=
  smoothTransition.contDiff.of_le (le_inf _)

private theorem st_bound (k : ℕ) : ∃ C, ∀ t, jnorm k smoothTransition t ≤ C := by
  have hc : Continuous (jnorm k smoothTransition) :=
    continuous_iff_continuousAt.mpr fun _ => (st_smooth _).contDiffAt.continuousAt_jnorm
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 1) hc.continuousOn
  refine ⟨max 1 B, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (ge_mem_nhds ht).mono fun _ => smoothTransition.zero_of_nonpos
    rw [jnorm_congr he, jnorm_const, norm_zero]
    exact zero_le_one.trans (le_max_left ..)
  rcases lt_or_ge 1 t with ht'|ht'
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (le_mem_nhds ht').mono fun _ => smoothTransition.one_of_one_le
    rw [jnorm_congr he, jnorm_const, norm_one]
    exact le_max_left ..
  exact (le_abs_self _).trans ((hB t ⟨ht,ht'⟩).trans (le_max_right ..))

private theorem ramp_bound (σ : ℝ) (k : ℕ) :
    ∃ C, ∀ p d : ℝ, 1 ≤ d → ∀ t, jnorm k (ramp σ p d).slope t ≤ C := by
  obtain ⟨B,hB⟩ := st_bound k
  refine ⟨‖σ‖ * B, fun p d hd t => ?_⟩
  let L := -d⁻¹ • (1 : ℝ →L[ℝ] ℝ)
  have hL : ‖L‖ ≤ 1 := by
    simpa [L,norm_smul,abs_of_pos (one_pos.trans_le hd)] using inv_le_one_of_one_le₀ hd
  have he : (ramp σ p d).slope = σ • (fun t => (smoothTransition ∘ L) (-p+t)) := by
    funext t
    rw [ramp_slope, Pi.smul_apply, smul_eq_mul]
    change _ = σ * smoothTransition (-d⁻¹ * (-p + t))
    rw [show -d⁻¹ * (-p+t) = (p-t)/d by ring]
  have hc := (st_smooth k).comp L.contDiff
  have hc' : ContDiff ℝ k (fun t => (smoothTransition ∘ L) (-p+t)) :=
    hc.comp (contDiff_const.add contDiff_id)
  rw [he, jnorm_const_smul _ hc'.contDiffAt, jnorm_comp_add_left]

  refine mul_le_mul_of_nonneg_left ((jnorm_comp_clm L (st_smooth _).contDiffAt).trans ?_)
    (norm_nonneg _)
  rw [max_eq_left hL, one_pow, one_mul]
  exact hB _

theorem ramp_final (hs : 0 < σ) (hd : 1 ≤ d) : (ramp σ p d).Final σ := by
  have hd' := one_pos.trans_le hd
  refine ⟨⟨ramp_smooth, fun k => (ramp_bound σ k).imp fun _ h => h p d hd,
    fun t => (ramp_range hs.le t).1⟩, hs, ?_, ?_⟩
  · exact (eventually_le_atBot _).mono fun _ => ramp_left hd'
  · exact (eventually_ge_atTop p).mono fun _ ht => ⟨ramp_log hd' ht,ramp_right hd' ht⟩

theorem ramp_control (hs : 0 < σ) (k : ℕ) :
    ∃ C, ∀ p d : ℝ, 1 ≤ d → (ramp σ p d).Control k C :=
  let ⟨B,hB⟩ := ramp_bound σ k
  (control_family k B).imp fun _ h p d hd => h _ (ramp_final hs hd).proper (hB p d hd)

theorem ramp_slow (σ : ℝ) :
    ∃ C, ∀ p d t s : ℝ, 0 < d →
      |(ramp σ p d).slope t - (ramp σ p d).slope s| ≤ C * |t-s| / d := by
  obtain ⟨B,hB⟩ := st_bound (0+1)
  have hl : LipschitzWith B.toNNReal smoothTransition := by
    refine lipschitzWith_of_nnnorm_fderiv_le ((st_smooth 1).differentiable (by simp)) ?_
    intro t
    specialize hB t
    rw [jnorm_succ', jnorm_zero] at hB
    exact NNReal.coe_le_coe.mp ((le_max_right ..).trans (hB.trans (le_coe_toNNReal B)))
  refine ⟨|σ| * (B.toNNReal : ℝ), fun p d t s hd => ?_⟩
  have h := hl.dist_le_mul ((p-t)/d) ((p-s)/d)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, show p-t-(p-s) = -(t-s) by ring, abs_div,
    abs_neg, abs_of_pos hd] at h
  rw [ramp_slope, ramp_slope, ← mul_sub, abs_mul, mul_assoc, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight
