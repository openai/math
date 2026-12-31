module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Scene.Play
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.VectorCalculus.LieDerivative

/-! # Building blocks

Perform generators (pulse fields and silent corrections) and the pullback
operation for our scheduling engine. See also `Dispatch` for operations
requiring high-order splitting.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Scene

open Analysis.AsymptoticField Set
open scoped ContDiff FastVector

section

/-! ## Autonomous fields and the solidity invariant -/

variable {s : Scene}

variable {v w : s.Fields}

namespace Solid

theorem regular (h : s.Solid v) :
    Ev i, ∀ j, Regular (s.support i) (v i j) := by
  filter_upwards [h.spatial.smooth, h.solenoidal, h.support] with i sm hd hp
  exact fun j => ⟨s.compact i, sm j, hd j, hp j⟩

theorem exists_auto (h : s.Solid v) :
    ∃ F : s.Paths, Ev i, ∀ j, Auto (s.support i) (v i j) (F i j) := by
  suffices Ev i, ∃ F : s.J i → Motion, ∀ j, Auto (s.support i) (v i j) (F j) from
    holds_exists_dep.mp this
  filter_upwards [h.regular] with i hi
  exact Classical.axiomOfChoice (fun j => (hi j).motion)

theorem congr (h : s.Solid v) (e : Ev i, v i = w i) : s.Solid w where
  support := (e.and h.support).mono fun _ ⟨hi, hp⟩ => hi ▸ hp
  solenoidal := (e.and h.solenoidal).mono fun _ ⟨hi, hd⟩ => hi ▸ hd
  spatial j x := (h.spatial j x).congr (e.mono fun _ hi => congrFun (congrFun hi.symm _))

theorem smul {a : RepresentativeSequence ℝ} (h : s.Solid v) (ha : Cheap s.l.N a) :
    s.Solid (fun i j => a i • v i j) where
  support := h.support.mono fun _ hi j x hx => by rw [Pi.smul_apply, hi j x hx, smul_zero]
  solenoidal := h.solenoidal.mono fun _ hi
    j => by rw [coordDivergence_op.const_smul_pi, hi, smul_zero]
  spatial j x := (h.spatial j x).const_smul (ha.weaken s.l.N_weight)

private theorem bracket_div {K} {v w : VF} (hv : Regular K v) (hw : Regular K w) :
    coordDivergence (lieBracket v w) = 0 := by
  have hk : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ _)
  funext x
  rw [coordDivergence_lieBracket (hv.smooth.contDiffAt.of_le hk) (hw.smooth.contDiffAt.of_le hk),
    hw.div, hv.div]
  simp [advect_eq_fderiv]

theorem bracket (hv : s.Solid v) (hw : s.Solid w) :
    s.Solid (fun i j => lieBracket (v i j) (w i j)) where
  support := by
    filter_upwards [hv.support, hw.support] with i hv hw j x hx
    rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv, hv j x hx, hw j x hx, map_zero, map_zero,
      sub_self]
  solenoidal := (hv.regular.and hw.regular).mono fun _ h j => bracket_div (h.1 j) (h.2 j)
  spatial j x := by
    have a := hv.spatial j x
    have b := hw.spatial j x
    apply ((b.fderiv.clm_apply a).sub (a.fderiv.clm_apply b)).congr
    exact holds_of_all fun _ _ => by simp only [lieBracket, advect_eq_fderiv]

variable {α : ℕ → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

theorem sum {v : ∀ i, α i → s.J i → VF}
    (hv : ∀ a : ∀ i, α i, s.Solid (fun i => v i (a i)))
    (hs : s.Spatial (fun i j => ∑ a, v i a j)) :
    s.Solid (fun i j => ∑ a, v i a j) := by
  have h : Ev i, ∀ a j, Regular (s.support i) (v i a j) :=
    holds_all_dep.mpr fun a => (hv a).regular
  refine ⟨h.mono fun i hi j x hx => ?_, h.mono fun i hi j => ?_, hs⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => (hi a j).support x hx
  · rw [show (∑ a, v i a j) = (fun y => ∑ a, v i a j y) from funext fun _ => Finset.sum_apply ..]
    funext x
    rw [coordDivergence_op.sum (fun a _ => (hi a j).smooth.differentiable (by simp) x)]
    exact Finset.sum_eq_zero fun a _ => congrFun (hi a j).div x

end Solid

namespace Reach

theorem congr (h : s.Reach v) (e : Ev i, v i = w i) : s.Reach w where
  toSolid := h.toSolid.congr e
  play seg := h.play { seg with
    velocity := (e.and seg.velocity).mono fun _ hi => by rw [hi.1]; exact hi.2 }

theorem scale {a : RepresentativeSequence ℝ} (h : s.Reach v) (ha : Cheap s.l.N a) :
    s.Reach (fun i j => a i • v i j) where
  toSolid := h.toSolid.smul ha
  play seg := h.play { seg with
    duration := seg.duration.mul ha
    velocity := seg.velocity.mono fun _ hi j t => (hi j t).trans (smul_smul ..) }

end Reach

end

section

/-! ## Performing leaves -/

open Motion
variable {s : Scene}

section Quiet

/-! If the motion is consistently very small in **value**, play it using
zero pulse. Interpolate displacement bounds before taking derivatives to
recover the small velocity. This is used also in splitting, to perform the
residual after a short word. -/

private theorem small_disp_jet {F : Motion} {P L : ℝ}
    (hf : F.Bound P) (hL : 0 < L) (hd : ∀ z, ‖F.disp z‖ ≤ (L ^ 2)⁻¹) (k : ℕ) (z : ℝ × R3) :
    JetBoundAt k 2 (P * (2 * interpCost 2 ^ 2))⁻¹ (fun p => L • F.disp p) z (2 * P) := by
  have hp := hf.pos
  have hj : JetBoundOn (2 * k) 2 (1 / P) F.disp (Metric.closedBall z (1 / P)) P :=
    fun y _ => hf.fwd _ y
  rw [show (P * (2 * interpCost 2 ^ 2))⁻¹ = 1 / P / (2 * interpCost 2 ^ 2) by
    rw [one_div, div_eq_mul_inv, mul_inv]]
  refine ((hj.interp_sqrt (by positivity) (fun y _ => hd y)).const_smul L).weaken ?_
  rw [Real.norm_of_nonneg hL.le, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hL.le,
    mul_left_comm, ← mul_assoc L, mul_inv_cancel₀ hL.ne', one_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_left hp.le |>.mpr (le_self_pow₀ hf.one_le (by decide)))
    zero_le_two

private theorem small_velocity_good {F : s.Paths} (hm : s.Tame F)
    (hd : Ev i, ∀ j z, ‖(F i j).disp z‖ ≤ (s.l.prec i ^ 2)⁻¹)
    (j : s.Keys) (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    JGood s.l.H (fun i p => s.l.prec i • Function.uncurry (F i (j i)).velocity p)
      (fun i => (t i, x i)) := by
  obtain ⟨c, hc⟩ := hm.fine
  have dgood (q : RepresentativeSequence (ℝ × R3)) :
      JGood s.l.H (fun i p => s.l.prec i • (F i (j i)).disp p) q := by
    have hb := s.l.H.cheap_pow c
    refine JGood.of (hb.mul (Cheap.const (2 * interpCost 2 ^ 2))) ((Cheap.const 2).mul hb) ?_ ?_
    · have := interpCost_pos 2
      exact (s.l.H.pow_pos c).mono fun _ hi => mul_pos hi (by positivity)
    internal i
    exact fun k => small_disp_jet (hc (j i)).bound (s.l.prec_pos i) (hd (j i)) k _
  have hi := JReg.id.fst.prodMk ((hm t).bwd.reg j x)
  have g := ((dgood _).fderiv.comp_reg hi).clm_apply (JGood.const (Cheap.const ((1, 0) : ℝ × R3)))
  apply g.congr
  internal i []
  intro z
  have hs := (F i (j i)).smooth_disp.differentiable (by simp)
  rw [fderiv_fun_const_smul (hs _), smul_apply, Motion.fderiv_disp, Motion.apply_symm_apply]
  rfl

theorem quiet_score {F : s.Paths} (h : s.Tame F)
    (hd : Ev i, ∀ j z, ‖(F i j).disp z‖ ≤ (s.l.prec i ^ 2)⁻¹) :
    ∃ c : ℕ, Ev i, s.Scored i (s.l.H i ^ c) (F i) (fun _ => 0) := by
  obtain ⟨c, hc⟩ := JGood.uniform s.l.H
    (fun i (u : s.J i × ℝ × R3) p => s.l.prec i • Function.uncurry (F i u.1).velocity p)
    (fun _ u => u.2) (fun u => small_velocity_good h hd (fun i => (u i).1)
      (fun i => (u i).2.1) (fun i => (u i).2.2))
  refine ⟨c, ?_⟩
  internal i [hc]
  refine ⟨fun j => ⟨Pulsed.zero, fun _ _ _ => rfl, fun _ => coordDivergence_op.zero,
    fun _ => s.zero i, contDiff_const, ?_⟩, ?_⟩
  · intro k z
    rw [sub_zero, div_eq_inv_mul]
    have g := (hc (j, z) k).const_smul (s.l.prec i)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (s.l.prec_pos i).le)] at g
    exact g.congr (Filter.Eventually.of_forall fun _ =>
      (inv_smul_smul₀ (s.l.prec_pos i).ne' _).symm)
  · intro _ j a d e _ t x
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (pow_nonneg (s.l.H.pos i).le _) (s.nonneg e)

end Quiet

section Ramp

/-- Turn a unit-time Motion segment into a move by following the ramp. -/
def stop (F : Motion) : Motion := F.reparam ramp smooth_ramp

@[simp] theorem stop_apply (F : Motion) (t : ℝ) : stop F t = F (ramp t) := rfl

theorem ramp_mem (t : ℝ) : ramp t ∈ Icc (0 : ℝ) 1 := ⟨ramp_nonneg _, ramp_le _⟩

theorem stop_move {F : Motion} (h : F 0 = id) : (stop F).IsMove where
  start t ht := by rw [stop_apply, ramp_left (ht.trans (by norm_num)), h]
  stop t ht := by
    rw [stop_apply, stop_apply, ramp_one, ramp_right ((by norm_num : (3 : ℝ) / 4 ≤ 1).trans ht)]

private theorem ramp_good {P : Rate} (t : RepresentativeSequence ℝ) : JGood P (fun _ => ramp) t := by
  have hi : JReg P (fun _ t => 2 * t - 1 / 2) t := by
    simpa only [sub_eq_add_neg, two_mul] using
      ((JReg.id (P := P) (x := t)).add JReg.id).add (JReg.const (fun _ => -((1 : ℝ) / 2)))
  have ho (x : RepresentativeSequence ℝ) : JGood P (fun _ => Real.smoothTransition) x := by
    refine JGood.of (.const 2048) (.const 36) (holds_const.mpr (by norm_num)) ?_
    internal i
    intro k
    rw [← one_div]
    exact jetAt_smoothTransition _
  exact (ho _).comp_reg hi

theorem tame_stop {F : s.Paths}
    (h : ∀ (t : RepresentativeSequence ℝ), (Ev i, t i ∈ Icc (0 : ℝ) 1) → s.TameAt F t) :
    s.Tame (fun i j => stop (F i j)) :=
  fun t => (h (fun i => ramp (t i)) (holds_of_all fun _ => ramp_mem _)).reparam
    (ramp_good t).reg (fun _ => smooth_ramp)

private theorem envelope_bound : ∃ C, ∀ t, |envelope t| ≤ C := by
  have h := profile_envelope
  have hp : Function.support envelope ⊆ Ioo (1 / 4) (3 / 4) :=
    fun t ht => of_not_not fun hn => ht (h.supp t hn)
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hp.trans Ioo_subset_Icc_self)
  exact hc.exists_bound_of_continuous h.smooth.continuous

theorem Shadows.self {i : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (g : VF) :
    s.Shadows i δ g g 0 :=
  ⟨0, by simp, fun x => ⟨_, (dist_self _).le.trans hd, s.refl i _⟩⟩

variable {F : s.Paths}

/-- If we can score the ramped motion, play it exactly. -/
theorem play_stop
    (h : ∀ (t : RepresentativeSequence ℝ), (Ev i, t i ∈ Icc (0 : ℝ) 1) → s.TameAt F t)
    (h₀ : Ev i, ∀ j, F i j 0 = id)
    (hs : Ev i, ∀ j, (F i j).SupportedIn (s.support i))
    (hc : ∃ c : ℕ, Ev i,
      ∃ w, s.Scored i (s.l.H i ^ c) (fun j => stop (F i j)) w)
    {δ} (hd : s.Tolerance δ) :
    s.Play (fun i j => F i j 1) (s.tracks F δ) := by
  obtain ⟨c, hc⟩ := hc
  apply Play.of (tame_stop h) (s.l.H.cheap_pow c) 0
  have hp := hd.pos
  internal i
  refine ⟨pow_pos (s.l.H.pos i) _, hc, fun j =>
    ⟨stop_move (h₀ j), (hs j).reparam _ _, by simp, fun t _ => ?_⟩⟩
  exact ⟨0, le_rfl, _, ramp_mem t, .self hp.le _⟩

theorem play_quiet
    (h : ∀ (t : RepresentativeSequence ℝ), (Ev i, t i ∈ Icc (0 : ℝ) 1) → s.TameAt F t)
    (h₀ : Ev i, ∀ j, F i j 0 = id)
    (hs : Ev i, ∀ j, (F i j).SupportedIn (s.support i))
    (hc : Ev i, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖F i j t x - x‖ ≤ (s.l.prec i ^ 2)⁻¹)
    {δ} (hd : s.Tolerance δ) :
    s.Play (fun i j => F i j 1) (s.tracks F δ) := by
  obtain ⟨c, hc⟩ := quiet_score (tame_stop h)
    (hc.mono fun _ hi j z => hi j _ (ramp_mem z.1) z.2)
  exact play_stop h h₀ hs ⟨c, hc.mono fun _ hi => ⟨_, hi⟩⟩ hd

end Ramp

section Leaves

variable {v : s.Fields}

/-- An allowed Lip leaf: the ramped motion velocity itself is a single pulse. -/
theorem reach_leaf (hv : s.Solid v) (ha : Ev i, ∀ j, v i j ∈ s.allowed i)
    (hl : s.Lip v) : s.Reach v where
  toSolid := hv
  play {a F δ} h hd := by
    obtain ⟨d, hl⟩ := hl
    obtain ⟨C, hC⟩ := envelope_bound
    have ha' := (h.duration.weaken s.l.NH).abs
    obtain ⟨c, hc⟩ := (((Cheap.const C).mul ha').mul (s.l.H.cheap_pow d)).bound
    refine play_stop h.tame h.init h.support ⟨c, ?_⟩ hd
    have hs := h.support
    have hv := h.velocity
    internal i
    have vel j t : (stop (F i j)).velocity t = (envelope t * a i) • v i j := by
      funext x
      rw [stop, Motion.velocity_reparam, hv]
      exact (mul_smul (envelope t) (a i) _).symm
    refine ⟨fun j => (stop (F i j)).velocity, fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp_rw [funext (vel j), mul_smul]
      exact Pulsed.single profile_envelope (one_le_pow₀ (s.l.H.one i)) _
    · intro t x hx
      exact ((hs j).reparam ramp smooth_ramp).velocity t hx
    · exact Motion.coordDivergence_velocity _
    · intro t
      rw [vel]
      exact s.smul i _ _ (ha _)
    · exact Motion.smooth_velocity _
    · intro k z
      rw [sub_self]
      exact JetBoundAt.zero.weaken (div_nonneg (pow_nonneg (s.l.H.pos i).le _) (s.l.prec_pos i).le)
    · intro _ j z r hr hz t x
      simp only [vel, Pi.smul_apply]
      simp_rw [smul_comm _ (envelope t * a i)]
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |envelope t| * |a i| * (s.l.H i ^ d * r) :=
          mul_le_mul_of_nonneg_left (hl _ j z r hr hz x) (by positivity)
        _ ≤ (C * |a i| * s.l.H i ^ d) * r := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)) (pow_nonneg (s.l.H.pos i).le _))
            (s.nonneg hr)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (s.nonneg hr)

theorem reach_tiny (hv : s.Solid v)
    (he : Ev i, ∀ j x, ‖v i j x‖ ≤ (s.l.H i ^ (8 * s.l.p i))⁻¹) :
    s.Reach v where
  toSolid := hv
  play {a F δ} h hd := by
    refine play_quiet h.tame h.init h.support ?_ hd
    obtain ⟨c, hc⟩ := h.duration.weaken s.l.NH
    have hp := s.l.huge c
    have h₀ := h.init
    have hvel := h.velocity
    internal i
    have hn := s.l.prec_pos i
    have ha : ‖a i‖ ≤ s.l.prec i ^ 2 := by
      rw [Levels.prec, ← pow_mul]
      exact hc.trans (pow_le_pow_right₀ (s.l.H.one i) (by omega))
    intro j t ht x
    have hb u y : ‖(F i j).velocity u y‖ ≤ (s.l.prec i ^ 2)⁻¹ := by
      rw [hvel, Pi.smul_apply, norm_smul]
      refine (mul_le_mul ha (he j y) (norm_nonneg _) (by positivity)).trans ?_
      have eq : s.l.H i ^ (8 * s.l.p i) = (s.l.prec i ^ 2) ^ 2 := by
        rw [Levels.prec, ← pow_mul, ← pow_mul]
        congr 1
        omega
      rw [eq]
      field_simp
      exact le_rfl
    have g := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => ((F i j).hasDerivAt u x).hasDerivWithinAt)
      (fun u _ => hb _ _) t ht
    rw [h₀, id_eq, sub_zero] at g
    exact g.trans (mul_le_of_le_one_right (by positivity) ht.2)

end Leaves

end

section

/-! ## Conjugating a performance by an excursion -/

/-- Coordinate change using an excursion endpoint H(1). -/
def via (H F : Motion) : Motion :=
  ((H.freeze 1).trans F).trans (H.symm.freeze 1)

/-- Pullback of a field by the excursion endpoint. -/
def viaField (H : Motion) (v : VF) : VF :=
  fun x => H.B 1 x (v (H 1 x))

theorem via_apply (H F : Motion) (t x) :
    via H F t x = H.symm 1 (F t (H 1 x)) := rfl

theorem via_velocity (H F : Motion) (t) :
    (via H F).velocity t = viaField H (F.velocity t) := by
  refine congrFun (Motion.velocity_eq (v := fun τ => viaField H (F.velocity τ)) ?_) t
  intro τ x
  rw [viaField, Motion.B, via_apply, Motion.apply_symm_apply]
  exact (H.symm.diff 1 _).hasFDerivAt.comp_hasDerivAt τ (F.hasDerivAt τ (H 1 x))

theorem via_velocity_inv {H F : Motion} {t a : ℝ} {v : VF}
    (h : F.velocity t = a • viaField H v) :
    (via H.symm F).velocity t = a • v := by
  rw [via_velocity, h]
  funext y
  obtain ⟨x, rfl⟩ := (H.bijective 1).2 y
  simp [viaField]

theorem via_div {K} (H : Motion) {v : VF} (h : Regular K v) :
    coordDivergence (viaField H v) = 0 := by
  obtain ⟨F, hf⟩ := h.motion
  rw [← hf.velocity 0, ← via_velocity]
  exact Motion.coordDivergence_velocity ..

private theorem via_supp {H F : Motion} {K} (h : H.SupportedIn K) (f : F.SupportedIn K) :
    (via H F).SupportedIn K :=
  ((h.freeze _).trans f).trans (h.symm.freeze _)

local notation "Ⅰ" => Icc (0 : ℝ) 1

private theorem abs_time {t} (h : t ∈ Ⅰ) : |t| ≤ 1 :=
  (abs_of_nonneg h.1).trans_le h.2

/-- The excursion as a motion. -/
structure Trip (s : Scene) (v : s.Fields) (H : s.Paths) : Prop where
  auto : Ev i, ∀ j, Auto (s.support i) (v i j) (H i j)
  tame : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ Ⅰ) → s.TameAt H t
  exp : Ev i, ∀ j, ∀ t ∈ Ⅰ, ∃ k, |k| ≤ s.l.K i ^ 8 ∧
    ∀ x, s.rel i k x (H i j t x)

variable {s : Scene} {v w : s.Fields} {H F : s.Paths}

private theorem trip_of_excursion {Φ} (hv : s.Solid v) (e : s.Excursion v Φ) :
    ∃ H, s.Trip v H ∧ Ev i, ∀ j, Φ i j = (H i j).toFun := by
  obtain ⟨H, h⟩ := hv.exists_auto
  have eq : Ev i, ∀ j, Φ i j = (H i j).toFun := by
    filter_upwards [h, e.init, e.ode] with i h hi he j
    funext t x
    rw [(h j).act]
    exact ((h j).vc.flow_eq' (mem_univ 0) (mem_univ t) (γ := fun u => Φ i j u x)
      (fun u _ => (he j x u).hasDerivWithinAt) (congrFun (hi j) x)).symm
  have g (t : RepresentativeSequence ℝ) (ht : Ev i, |t i| ≤ 1) : s.Controlled H t := by
    have joint (j : s.Keys) (x : RepresentativeSequence R3) :
        JGood (s.l.weight x) (fun i => (H i (j i)).disp) (fun i => (t i, x i)) :=
      (e.spatial j x t ht).congr (eq.mono fun _ hi _ => by rw [Motion.disp, hi])
    exact ⟨fun j x => (joint j x).weaken s.l.weight_H,
      fun j x => (joint j x).comp_reg ((JReg.const t).prodMk .id)⟩
  refine ⟨H, ⟨h, ?_, ?_⟩, eq⟩
  · intro t ht
    have hp := ht.mono fun _ => abs_time
    refine ⟨g t hp, ?_⟩
    have hr : JReg s.l.H (fun _ y => -y) t := by
      have ht' : Cheap s.l.H t := (Cheap.const (1 : ℝ)).of_norm_le hp
      exact (JGood.id ht').neg.reg
    apply ((g (fun i => -t i) (hp.mono fun _ hi => by rwa [abs_neg])).reparam
      hr (fun _ => contDiff_id.neg)).agrees
    exact h.mono fun i hi j =>
      ⟨univ, mem_univ _, uniqueDiffOn_univ, fun τ _ => (hi j).symm τ⟩
  · filter_upwards [e.exposed, eq] with i he hi j t ht
    simpa only [hi] using he j t (abs_time ht)

namespace Trip

variable (h : s.Trip v H)
include h

theorem one : s.TameAt H (fun _ => 1) :=
  h.tame _ (holds_of_all fun _ => ⟨zero_le_one, le_rfl⟩)

theorem solid (hw : s.Solid w) :
    s.Solid (fun i j => viaField (H i j) (w i j)) where
  support := by
    filter_upwards [h.auto, hw.support] with i ha hw j x hx
    rw [viaField, (ha j).support 1 x hx, hw j x hx, map_zero]
  solenoidal := hw.regular.mono fun _ hi j => via_div _ (hi j)
  spatial j x := by
    let y i := H i (j i) 1 (x i)
    have b := (h.one.bwd.light.reg j y).fderiv.clm_apply (hw.spatial j y)
    have f := h.one.fwd.light
    exact (b.weaken (f.weight j x)).comp_reg (f.reg j x)

theorem first : s.Segment v (fun _ => 1) H where
  duration := Cheap.const _
  init := h.auto.mono fun _ hi j => (hi j).init
  velocity := h.auto.mono fun _ hi j t => by rw [one_smul, (hi j).velocity]
  support := h.auto.mono fun _ hi j => (hi j).support
  tame := h.tame

theorem last : s.Segment v (fun _ => -1) (fun i j => (H i j).symm) where
  duration := Cheap.const _
  init := h.auto.mono fun _ hi j => by rw [(hi j).symm, neg_zero, (hi j).init]
  velocity := h.auto.mono fun i hi j t => by
    have e : (H i j).symm = (H i j).reparam (fun y => -y) contDiff_id.neg :=
      Motion.ext fun y => congrFun ((hi j).symm y)
    rw [e]
    funext x
    rw [Motion.velocity_reparam, (hi j).velocity, Pi.smul_apply]
    simp
  support := h.auto.mono fun _ hi j => (hi j).support.symm
  tame t ht := (h.tame t ht).symm

theorem middle {a : RepresentativeSequence ℝ}
    (seg : s.Segment (fun i j => viaField (H i j) (w i j)) a F) :
    s.Segment w a (fun i j => via (H i j).symm (F i j)) where
  duration := seg.duration
  init := seg.init.mono fun _ hi j => by
    funext
    simp only [via_apply, hi, id_eq, Motion.symm_apply_apply]
  velocity := seg.velocity.mono fun _ hi j t => via_velocity_inv (hi j t)
  support := (h.auto.and seg.support).mono fun _ hi j =>
    via_supp (hi.1 j).support.symm (hi.2 j)
  tame t ht :=
    let hf : s.TameAt (fun i j => (H i j).freeze 1) t :=
      h.one.reparam (.const _) (fun _ => contDiff_const)
    (hf.symm.trans (seg.tame t ht)).trans hf

theorem lip : ∃ c : ℕ, Ev i, ∀ j, ∀ t ∈ Ⅰ, ∀ x y,
    dist ((H i j).symm t x) ((H i j).symm t y) ≤ s.l.H i ^ c * dist x y := by
  obtain ⟨c, hc⟩ := Cheap.uniform s.l.H (fun i (z : s.J i × ↥Ⅰ × R3) =>
      fderiv ℝ ((H i z.1).symm z.2.1) z.2.2) fun z =>
    let t := h.tame _ (holds_of_all fun i => (z i).2.1.property)
    (t.bwd.light.reg (fun i => (z i).1) (fun i => (z i).2.2)).fderiv.val.weaken s.l.weight_H
  refine ⟨c, hc.mono fun i hi j t ht x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (H i j).symm.diff t z)
    (fun z _ => hi (j, ⟨t, ht⟩, z)) (mem_univ y) (mem_univ x)

end Trip

/-- Pay one additional credit for the coordinate change. Exposure is pulled
back through the *exact* excursion, using control of the inverse. -/
theorem Shadows.via {i n : ℕ} {g f u v : VF} {δ b : ℝ} (hb : 0 < b)
    (h : s.Shadows i (δ / b) g f n) (H : Motion) (t : ℝ)
    (exp : ∃ k, |k| ≤ s.l.K i ^ 8 ∧ ∀ x, s.rel i k x (H t x))
    (lip : ∀ x y, dist (H.symm t x) (H.symm t y) ≤ b * dist x y)
    (e : ∀ x, f (u x) = H t (v x)) :
    s.Shadows i δ (g ∘ u) v (n + 1) := by
  obtain ⟨k, hk, hg⟩ := h
  obtain ⟨a, ha, hea⟩ := exp
  refine ⟨a + k, ?_, fun x => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a k]
    exact (abs_add_le ..).trans (add_le_add hk ha)
  obtain ⟨y, hy, hy'⟩ := hg (u x)
  have hrel := hea (H.symm t y)
  rw [H.apply_symm_apply] at hrel
  refine ⟨H.symm t y, ?_, s.trans hrel hy'⟩
  have hdist := lip y (f (u x))
  rw [show H.symm t (f (u x)) = v x by rw [e, H.symm_apply_apply]] at hdist
  exact hdist.trans ((le_div_iff₀' hb).mp hy)

namespace Trip

private theorem leg (h : s.Trip v H)
    {a δ : RepresentativeSequence ℝ} (hd : s.Tolerance δ)
    (hw : s.Reach w) {G : s.Paths} (seg : s.Segment w a G)
      {u u' : s.Fields} {m : RepresentativeSequence ℕ}
    (hend : Ev i, ∀ j x, G i j 1 (u i j x) = u' i j x)
    (factor : Ev i, ∀ j, ∀ t ∈ Ⅰ, ∃ t' ∈ Ⅰ, ∃ t'' ∈ Ⅰ, ∀ x,
      G i j t (u i j x) = H i j t' (F i j t'' x)) :
    s.Plays u u' (fun i => slot (s.tracks F δ i) 3 (m i) (u i)) := by
  obtain ⟨c, lip⟩ := h.lip
  have hp := s.l.H.pow_pos c
  have tol : s.Tolerance (fun i => δ i / s.l.H i ^ c) :=
    ⟨(hd.pos.and hp).mono fun _ hi => div_pos hi.1 hi.2,
      ((s.l.H.cheap_pow c).mul hd.cheap).congr
        (holds_of_all fun _ => by rw [inv_div, div_eq_mul_inv])⟩
  apply (hw.play seg tol).use hend
  filter_upwards [hp, h.exp, lip, factor]
    with i hp he hl hf j _ _ g n ⟨t, ht, hg⟩
  obtain ⟨t', ht', t'', ht'', eq⟩ := hf j t ht
  exact ⟨_, le_rfl, fun _ _ =>
    ⟨t'', ht'', hg.via hp _ _ (he j t' ht') (hl j t' ht') eq⟩⟩

/-- The three legs of the conjugation. The prescribed segment is F.
The legs implement H(1), H(1) ∘ F(1) ∘ H(1)⁻¹ and H(1)⁻¹. Every intermediate
ideal prefix factors as H(t') ∘ F(t''), allowing the shadow step in `leg`. -/
theorem reach (h : s.Trip v H) (hv : s.Reach v) (hw : s.Reach w) :
    s.Reach (fun i j => viaField (H i j) (w i j)) where
  toSolid := h.solid hw.toSolid
  play {a F δ} seg hd := by
    let u (i k : ℕ) (j : s.J i) : VF :=
      match k with
      | 0 => id
      | 1 => H i j 1
      | 2 => H i j 1 ∘ F i j 1
      | _ => F i j 1
    have h1 : (1 : ℝ) ∈ Ⅰ := ⟨zero_le_one, le_rfl⟩
    refine play_chain (n := fun _ => 3) u (Cheap.const _) (holds_of_all fun _ => by decide)
      (holds_of_all fun _ _ => rfl) (holds_of_all fun _ _ => rfl) ?_
    intro m hm
    have cases : Ev i, m i = 0 ∨ m i = 1 ∨ m i = 2 := hm.mono fun _ hi => by omega
    rw [holds_or, holds_or] at cases
    rcases cases with e | e | e
    · refine ⟨BaseMap.id.congr (e.mono fun _ hi _ _ => by rw [hi]; rfl), ?_⟩
      apply h.leg hd hv h.first (e.mono fun _ hi _ _ => by rw [hi]; rfl)
      filter_upwards [e, seg.init] with i hi h0 j t ht
      exact ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, fun _ => by rw [hi, h0]; rfl⟩
    · refine ⟨h.one.base.congr (e.mono fun _ hi _ _ => by rw [hi]; rfl), ?_⟩
      have eq (i j t x) :
          via (H i j).symm (F i j) t (H i j 1 x) = H i j 1 (F i j t x) := by
        rw [via_apply, Motion.symm_symm, Motion.symm_apply_apply]
      apply h.leg hd hw (h.middle seg)
      · exact e.mono fun i hi j x => by rw [hi]; exact eq i j 1 x
      · exact e.mono fun i hi j t ht => ⟨1, h1, t, ht, fun x => by rw [hi]; exact eq i j t x⟩
    · have hf := (seg.tame _ (holds_of_all fun _ => h1)).base
      refine ⟨(hf.trans h.one.base).congr (e.mono fun _ hi _ _ => by rw [hi]; rfl), ?_⟩
      apply h.leg hd hv h.last
      · exact e.mono fun i hi j x => by rw [hi]; exact (H i j).symm_apply_apply _ (F i j 1 x)
      · filter_upwards [e, h.auto] with i hi ha j t ht
        have ht' : -t + 1 ∈ Ⅰ :=
          ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
        exact ⟨_, ht', 1, h1, fun x => by rw [hi, (ha j).symm]; exact (ha j).add ..⟩

end Trip

theorem Reach.conjugate {Φ} (hv : s.Reach v) (hw : s.Reach w) (e : s.Excursion v Φ) :
    s.Reach (fun i j => pull (Φ i j) (w i j)) := by
  obtain ⟨H, h, eq⟩ := trip_of_excursion hv.toSolid e
  apply (h.reach hv hw).congr
  filter_upwards [eq, h.auto] with i he ha
  funext j x
  rw [pull, he, ← (ha j).symm]
  rfl

end

end VorticityPreparation.PotentialSynthesis.Scene

end

end OAI.MathematicalPhysics.NavierStokes
