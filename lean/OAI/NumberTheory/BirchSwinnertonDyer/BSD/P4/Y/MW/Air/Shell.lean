module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.DiskLift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Tuck

/-!
# Archimedean disk estimates
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Air
open Common Filter Topology
open Asymptotics

section
variable {f : ℂ → ℝ}

private lemma inflate {k : ℕ} {P : ℂ → Prop} {M : ℝ} (hm : ∀ t, P t → f t ≤ M)
    (h : ∃ C, ∀ᶠ t in 𝓝 (0 : ℂ), f t ≤ C * ‖t‖^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, P t → f t ≤ C * ‖t‖^k := by
  obtain ⟨C,h⟩ := h
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp h
  let B := max 1 (max C (M / r^k))
  have bp := one_pos.trans_le (show 1 ≤ B from le_max_left ..)
  refine ⟨B, bp, fun t ht => ?_⟩
  by_cases he : ‖t‖ < r
  · exact (h (by simpa)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (by positivity))
  apply (hm t ht).trans
  have h' : M ≤ B * r^k := (div_le_iff₀ (by positivity)).mp
    (le_max_of_le_right (le_max_right ..))
  apply h'.trans
  gcongr
  exact not_lt.mp he

private lemma radial {F : T ℂ → ℝ} {k : ℕ} {P : T ℂ → Prop} {M : ℝ}
    (hm : ∀ x, P x → F x ≤ M)
    (h : ∃ C, ∀ᶠ t in 𝓝 (0 : ℂ), F (expC t) ≤ C * ‖t‖^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P x → F x ≤ C * rad x ^ k := by
  obtain ⟨C,hC,h⟩ := inflate (fun t => hm (expC t)) h
  refine ⟨_, mul_pos hC (pow_pos (one_pos.trans_le one_le_scale) k), fun x hx => ?_⟩
  obtain ⟨v,rfl,hv⟩ := exists_min x
  rw [mul_assoc, ← mul_pow, ← hv]
  apply (h (period v) hx).trans
  gcongr
  exact norm_period_le v

private lemma entire {n} (s : V ℂ n) :
    ∃ (f : ℂ → ℂ) (c : ℝ), AnalyticAt ℂ f 0 ∧
      ∀ t, sz s (expC t) = ‖f t‖ * Real.exp (c * ‖t‖ ^ 2) := by
  obtain ⟨c,h,-⟩ := tuned.sound
  obtain ⟨f,hf,e⟩ := h s 0
  exact ⟨f, -(c*n), hf _, fun t => by simpa using e t⟩

private lemma linear {n} (s : V ℂ n) (hs : sz s 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, sz s x ≤ C * rad x := by
  obtain ⟨f,c,hf,e⟩ := entire s
  have h0 : f 0 = 0 := by simpa [hs] using (e 0).symm
  obtain ⟨C,hC⟩ := hf.differentiableAt.isBigO_sub.bound
  have he : ContinuousAt (fun t : ℂ => Real.exp (c * ‖t‖^2)) 0 := by fun_prop
  simpa using radial (P := fun _ => True) (k := 1) (fun x _ => sz_le_loud s x)
    ⟨2*C, by
      filter_upwards [hC, he.eventually (gt_mem_nhds (a := 2) (by norm_num))] with t h hn
      rw [h0, sub_zero, sub_zero] at h
      rw [e, mul_assoc, mul_comm, pow_one]
      exact mul_le_mul hn.le h (norm_nonneg _) (by norm_num)⟩

-- Taylor remainder as also in AffChart.isBigO_coord_exp.
private lemma even_bound (ha : AnalyticAt ℝ f 0) (he : ∀ t, f (-t) = f t) (h0 : f 0 = 0) :
    ∃ C, ∀ᶠ t in 𝓝 0, |f t| ≤ C * ‖t‖ ^ 2 := by
  obtain ⟨p,hp⟩ := ha
  have h := hp.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
  let L := continuousMultilinearCurryFin1 ℝ ℂ ℝ (p 1)
  have hb : (fun t => f t - L t) =O[𝓝 0] (fun t => ‖t‖ ^ 2) := by
    simpa [Function.comp_def,h0,pow_two] using! h
  obtain ⟨C,hC⟩ := hb.bound
  refine ⟨C,?_⟩
  have ht : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by simpa using (@tendsto_id ℂ (𝓝 0)).neg
  filter_upwards [hC, ht.eventually hC] with t h₁ h₂
  rw [he,map_neg,norm_neg] at h₂
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖t‖),abs_le] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_sq {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℝ (fun t => ‖f t‖ ^ 2) 0 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hr := (Complex.reCLM.analyticAt _).comp h.restrictScalars
  have hi := (Complex.imCLM.analyticAt _).comp h.restrictScalars
  exact (hr.mul hr).add (hi.mul hi)

private lemma stamp_log : AnalyticAt ℝ (fun t => Real.log (stamp (expC t))) 0 := by
  obtain ⟨f,c,hf,e⟩ := entire ((σ ℂ).pow 1)
  have h : AnalyticAt ℝ (fun t => stamp (expC t) ^ 2) 0 := by
    simp_rw [stamp, e, mul_pow]
    exact (norm_sq hf).mul (((analyticAt_const.mul (norm_sq analyticAt_id)).rexp).pow _)
  have h2 : AnalyticAt ℝ (fun t => (1/2:ℝ) * Real.log (stamp (expC t) ^ 2)) 0 :=
    analyticAt_const.mul ((analyticAt_log (by simp)).comp h)
  refine h2.congr (.of_forall fun t => ?_)
  dsimp only
  rw [Real.log_pow]
  ring

/-- The norm is even, so its log vanishes quadratically.
Extend the estimate to the whole region in which we need it. -/
private lemma stamp_bound {b} (h : Cap ℂ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : T ℂ, b⁻¹ ≤ stamp x → |Real.log (stamp x)| ≤ C * rad x ^ 2 := by
  refine radial (M := Real.log b) ?_
    (even_bound stamp_log (fun t => by rw [map_neg,tuned.even]) (by simp))
  intro x hx
  have hb := inv_pos.mpr (one_pos.trans_le h.one_le)
  rw [abs_le, ← Real.log_inv]
  exact ⟨Real.log_le_log hb hx, Real.log_le_log (hb.trans_le hx) (h.stamp_le x)⟩

end

/-- Distance control along an analytic disk. Lift to an analytic logarithm. -/
private lemma put_rad_le (D : Bud ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → rad (D.put t) ≤ C * ‖t‖ := by
  obtain ⟨f,-,hf,e⟩ := Travel.disk_analytic (G := (E ℂ).toGS) (z := 0)
    (one_pos.trans D.wide) (fun w hw => DiskSeries.analyticPtAt_family
      (X := (E ℂ).space) (σ := .id ℂ) D.frame.point w (by simpa using hw))
  let g : ℂ → ℂ := fun t => z (f t)
  have h : AnalyticAt ℂ g 0 := (z.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hf
  have eg (t) (ht : ‖t‖ ≤ 1) : expC (g t) = D.put t := by
    unfold g
    rw [expC_apply, LinearEquiv.symm_apply_apply, ← D.eval _ ht]
    refine (e t (by simpa using ht.trans_lt D.wide)).trans ?_
    exact Sch.map_congr _ (DiskSeries.evaluate_of_lt t (ht.trans_lt D.wide)) _
  obtain ⟨C,hC⟩ := h.differentiableAt.isBigO_sub.bound
  simpa using inflate (k := 1) (P := fun t => ‖t‖ ≤ 1)
    (fun t _ => rad_bound (D.put t)) ⟨scale*C, by
      filter_upwards [hC, Metric.closedBall_mem_nhds (0:ℂ) one_pos] with t he ht
      have hr := rad_expC_le (g t - g 0)
      rw [map_sub, eg _ (by simpa using ht), eg _ (by simp), D.put_zero, sub_zero] at hr
      rw [sub_zero] at he
      rw [mul_assoc,pow_one]
      exact hr.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans one_le_scale))⟩

private def both (x : T ℂ) := max (g x) (sz (τ ℂ) x)

private lemma both_nonneg (x : T ℂ) : 0 ≤ both x := le_max_of_le_left (g_nonneg _)

private lemma both_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x, both x ≤ C * rad x := by
  obtain ⟨A,ha,f⟩ := linear (θ ℂ) g_zero
  obtain ⟨B,hb,h⟩ := linear (τ ℂ) (by
    rw [sz_eq_zero, ← LineBundle.Section.one_le_order_iff, (tuned.rig ℂ).tau])
  exact ⟨max A B, by positivity, fun x => by
    rw [both,max_mul_of_nonneg _ _ (rad_nonneg x)]
    exact max_le_max (f x) (h x)⟩

variable {D : Bud ℂ} {b : ℝ}

private lemma onDisk (h : Cap ℂ b) (hd : D.Grows b)
    {t : ℂ} (ht : ‖t‖ ≤ 1) :
    let v := ‖D.δ‖ * ‖t‖
    let x := D.put t
    b⁻¹ ≤ stamp x ∧ v^2 ≤ b * g x ∧ g x ≤ b * v^2 ∧ v ≤ b^3 * both x := by
  intro v x
  have hb := one_pos.trans_le h.one_le
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hd.small) ht
  have e : g x = v^2 * stamp x := D.g_put _ ht
  have hs : b⁻¹ ≤ stamp x := (h.low x).trans (max_le (by
    rw [e]
    exact mul_le_of_le_one_left (stamp_nonneg _) (pow_le_one₀ hv hv')) le_rfl)

  rw [e]
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [← inv_mul_le_iff₀ hb,mul_comm]
    gcongr
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.stamp_le _) (by positivity)
  · rw [← inv_mul_le_iff₀ (by positivity)]
    apply le_max_of_le_right
    change _ ≤ sz (τ ℂ) (D.put t)
    rw [D.tau_put _ ht, ← inv_pow]
    rw [show b⁻¹^3 * v = v * b⁻¹ * b⁻¹^2 by ring]
    unfold v
    gcongr
    exact hd.unit t ht

/-- Compare distance and section sizes via a reference radius v.
On a single fixed disk, take the absolute value of the unscaled parameter;
elsewhere simply take one. -/
private lemma packet (h : Cap ℂ b) (hd : D.Grows b) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ∃ v : ℝ, 0 ≤ v ∧
      v^2 ≤ A * g x ∧ g x ≤ b * v^2 ∧ rad x ≤ A * v ∧ v ≤ A * both x := by
  obtain ⟨C,hC,f⟩ := put_rad_le D
  have hp := norm_pos_iff.mpr D.ne
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (b / ‖D.δ‖^2), eventually_ge_atTop b,
    eventually_ge_atTop (b^3), eventually_ge_atTop (C / ‖D.δ‖)] with A ha ha₁ ha₂ ha₃ ha₄
  refine ⟨one_pos.trans_le ha, fun x => ?_⟩
  by_cases hx : D.Cold b x
  · have hx' : 1 ≤ A * g x := by
      apply le_trans _ (mul_le_mul_of_nonneg_right ha₁ (g_nonneg _))
      rwa [div_mul_eq_mul_div, one_le_div (by positivity)]
    refine ⟨1, zero_le_one, ?_, ?_, ?_, hx'.trans (mul_le_mul_of_nonneg_left
      (le_max_left ..) (zero_le_one.trans ha))⟩
    · simpa
    · simpa using h.high x
    · simpa using (rad_bound x).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans ha)
  obtain ⟨t,ht,rfl⟩ := hd.cover x hx
  obtain ⟨-,h₁,h₂,h₃⟩ := onDisk h hd ht

  refine ⟨_, by positivity, h₁.trans (mul_le_mul_of_nonneg_right ha₂ (g_nonneg _)), h₂, ?_,
    h₃.trans (mul_le_mul_of_nonneg_right ha₃ (both_nonneg _))⟩
  rw [← mul_assoc]
  exact (f t ht).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp ha₄) (norm_nonneg _))

private lemma polar (h : Cap ℂ b) (hd : D.Grows b) :
    ∃ P : ℝ, b ≤ P ∧ ∀ x, (rad x)^2 ≤ P * g x ∧
      g x ≤ P * (rad x)^2 ∧ rad x ≤ P * both x := by
  obtain ⟨C,hC,f⟩ := both_le
  obtain ⟨A,hA,q⟩ := packet h hd
  have hb := zero_le_one.trans h.one_le
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (A^2*A),
    eventually_ge_atTop (b * (A*C)^2), eventually_ge_atTop (A*A)] with P hp h₁ h₂ h₃
  refine ⟨hp, fun x => ?_⟩
  obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄⟩ := q x
  have hr := rad_nonneg x
  have hg := g_nonneg x
  have hm := both_nonneg x
  refine ⟨?_,?_,?_⟩
  · grw [hv₃,mul_pow,hv₁,← mul_assoc,h₁]
  · grw [hv₂,hv₄,f x,← mul_assoc A,mul_pow,← mul_assoc,h₂]
  · grw [hv₃,hv₄,← mul_assoc,h₃]

/-! ## Scaling with grid spacing -/

private structure Ready (b C : ℝ) : Prop where
  cap : Cap ℂ b
  pos : 0 ≤ C
  lo (x : T ℂ) : rad x ^ 2 ≤ b * g x
  hi (x : T ℂ) : g x ≤ b * rad x ^ 2
  log (x : T ℂ) : b⁻¹ ≤ stamp x → |Real.log (stamp x)| ≤ C * rad x ^ 2

variable {C : ℝ}

private lemma reach (h : Ready b C) (hd : D.Grows b) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    rad (D.put t) ≤ b * (‖D.δ‖ * ‖t‖) ∧ ‖D.δ‖ * ‖t‖ ≤ b * rad (D.put t) := by
  obtain ⟨-,h₁,h₂,-⟩ := onDisk h.cap hd ht
  have hb := zero_le_one.trans h.cap.one_le
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq b, mul_assoc]
    grw [h.lo,h₂]
  · apply le_of_sq_le_sq _ (mul_nonneg hb (rad_nonneg _))
    rw [mul_pow b, sq b, mul_assoc]
    grw [h₁,h.hi]

variable {M : Dyad}

private lemma shell (h : Ready b C) (hd : D.Grows b) {t : ℂ} (ht : ‖t‖ ≤ 1)
    (hs : M.m * rad (D.put t) ≤ (1:ℝ)/2) :
    stamp (D.put t) ^ (M.m^2) ∈ Set.Icc (Real.exp C)⁻¹ (Real.exp C) := by
  let a := stamp (D.put t)
  have hlog : |Real.log (a ^ (M.m^2))| ≤ C := by
    rw [Real.log_pow,Nat.cast_pow,abs_mul,abs_of_nonneg (sq_nonneg (M.m : ℝ))]
    grw [h.log _ (onDisk h.cap hd ht).1]
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right h.pos (pow_le_one₀
      (mul_nonneg (by positivity) (rad_nonneg _)) (hs.trans (by norm_num)))
  rw [← Real.exp_neg, ← Real.exp_log (pow_pos (D.stamp_put t ht) _)]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hlog).1, Real.exp_le_exp.mpr (abs_le.mp hlog).2⟩

private lemma apart {x : T ℂ} (hs : M.m * rad x ≤ (1:ℝ)/2)
    (y : T ℂ) (hy : M.m • y = 0) (hy' : y ≠ 0) :
    (1:ℝ)/2 ≤ M.m * rad (x+y) := by
  have h := rad_sub_le (x+y) x
  rw [add_sub_cancel_left] at h
  have := (sep_tors M.m_pos hy hy').trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  linarith

private lemma half (h : Ready b C) {x : T ℂ} {d : ℝ} (hd : 0 < d)
    (hs : M.m * rad x ≤ (1:ℝ)/2) (hs' : d ≤ b * (M.m * rad x))
    (y : T ℂ) (hy : (2:ℕ) • y = 0) :
    d^2 / ((b*2)^2 * b) ≤ g ((M.m / 2) • x + y) := by
  have hb := one_pos.trans_le h.cap.one_le
  have e := rad_nsmul_le 2 ((M.m / 2) • x + y)
  rw [smul_add, ← mul_smul, M.twice_half, hy, add_zero, rad_nsmul _ hs, Nat.cast_ofNat] at e
  rw [div_le_iff₀ (by positivity), mul_comm (g _), mul_assoc]
  grw [hs',e,← mul_assoc b,mul_pow, h.lo]
  exact hd.le.trans hs'

private lemma draft (h : Ready b C) {d : ℝ} (hd : 0 < d) (hd' : b*d ≤ 1/2) :
    ∀ᶠ B in atTop, ∀ (M : Dyad) (D : Bud ℂ), D.Grows b →
      M.m * ‖D.δ‖ = d → D.Draft M B := by
  have hb := one_pos.trans_le h.cap.one_le
  have hd'' : d ≤ 1/2 := (le_mul_of_one_le_left hd.le h.cap.one_le).trans hd'
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop b, eventually_ge_atTop (Real.exp C),
    eventually_ge_atTop (d⁻¹ * b), eventually_ge_atTop (d^2 / ((b*2)^2 * b))⁻¹]
    with B h4 hB he hBd hfee M D hD hw
  have hm : 0 < (M.m : ℝ) := by exact_mod_cast M.m_pos

  have high (t : ℂ) (ht : ‖t‖ ≤ 1) : M.m * rad (D.put t) ≤ (1/2) * ‖t‖ := by
    grw [(reach h hD ht).1, mul_left_comm _ b, ← mul_assoc (M.m:ℝ), hw, ← mul_assoc,hd']
  have low (t : ℂ) (ht : ‖t‖ ≤ 1) : d * ‖t‖ ≤ b * (M.m * rad (D.put t)) := by
    grw [← hw,mul_assoc,(reach h hD ht).2,mul_left_comm _ b]
  have small (t : ℂ) (ht : ‖t‖ ≤ 1) : M.m * rad (D.put t) ≤ 1/2 :=
    (high t ht).trans (mul_le_of_le_one_right (by norm_num) ht)

  refine ⟨⟨hD.mono hB, h.cap.mono hB, .inr h4, fun t ht => ?_, fun t ht => ?_,
    fun t ht y hy hy' => ?_, fun t ht y hy => ?_⟩, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact Set.Icc_subset_Icc (inv_anti₀ (Real.exp_pos _) he) he
      (shell h hD ht (small t ht))
  · apply Bud.Cold.mono _ hB
    unfold Bud.Cold
    simpa [ht] using (onDisk h.cap hD ht.le).2.1
  · apply Bud.Cold.mono _ hB
    have hx := apart (small t ht) y hy hy'
    have hx' := le_of_mul_le_mul_left ((hw.trans_le hd'').trans hx) hm
    exact (pow_le_pow_left₀ (norm_nonneg _) hx' _).trans (h.lo _)
  · apply le_trans _ (half h hd (small t ht.le) (by simpa [ht] using low t ht.le) y hy)
    exact (inv_le_comm₀ (hb.trans_le hB) (by positivity)).mpr hfee
  · rw [hw,inv_le_comm₀ (hb.trans_le hB) hd]
    exact (le_mul_of_one_le_right (by positivity) h.cap.one_le).trans hBd
  · have hx := rad_nonneg (D.put t)
    apply le_trans _ (mul_le_mul_of_nonneg_right hBd (by positivity))
    rw [mul_assoc,le_inv_mul_iff₀ hd]
    exact low t ht
  · exact (high t ht).trans (mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)/2 ≤ 4).trans h4)
      (norm_nonneg _))

theorem airborne (h : Basalt) : Airborne := by
  obtain ⟨b,r,p,hr,h⟩ := h
  have mk (a : ℝ) (ha : 0 < a) (ha' : a ≤ r) :
      ∃ D : Bud ℂ, D.Grows b ∧ ‖D.δ‖ = a := by
    have ha'' : ‖(a : ℂ)‖ = a := by simp [abs_of_pos ha]
    obtain ⟨D,e,hD,-⟩ := h a (by exact_mod_cast ha.ne') (ha''.trans_le ha')
    exact ⟨D,hD,by rwa [e]⟩
  obtain ⟨D,hD,-⟩ := mk r hr le_rfl
  obtain ⟨b',c⟩ := (tuned.tight ℂ).cap
  obtain ⟨P,hP,h⟩ := polar (c.mono (le_max_left ..)) (hD.mono (le_max_right ..))
  have c' := c.mono ((le_max_left ..).trans hP)
  have hp := one_pos.trans_le c'.one_le
  refine ⟨⟨P,hp,h⟩, ?_⟩
  obtain ⟨C,hC,g⟩ := stamp_bound c'
  have ready : Ready P C := ⟨c',hC.le, fun x => (h x).1, fun x => (h x).2.1, g⟩
  obtain ⟨d,hd,hd',hdr⟩ : ∃ d : ℝ, 0 < d ∧ P*d ≤ 1/2 ∧ d ≤ r :=
    ⟨min (P⁻¹ * (1/2)) r, by positivity, (le_inv_mul_iff₀ hp).mp (min_le_left ..), min_le_right ..⟩

  obtain ⟨B,hB,f⟩ := ((eventually_ge_atTop 4).and (draft ready hd hd')).exists
  refine ⟨B,hB,fun M => ?_⟩
  have hm : 1 ≤ (M.m : ℝ) := by exact_mod_cast M.m_pos
  have hm' := one_pos.trans_le hm
  obtain ⟨D,hD,e⟩ := mk (d/M.m) (by positivity)
    ((div_le_self hd.le hm).trans hdr)
  exact ⟨D, f M D (hD.mono ((le_max_right ..).trans hP)) (by rw [e]; field_simp)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Air
