module

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleProof
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.TwoBridgeModel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic

/-!
# Powering and twisting
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Iterating one-step bounds -/

section

/-- Connect a plain roll endpoint to the identity. -/
def repeatStep (M : Motion) (L : ℝ) : ℕ → Motion
  | 0 => Motion.refl
  | n + 1 => (repeatStep M L n).trans (M.dilate (L ^ n))

theorem repeatStep_one (M : Motion) (L : ℝ) (t : ℝ) (n : ℕ) :
    repeatStep M L n 1 = rollPlain M L n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [repeatStep, Motion.trans_apply, ih]; rfl

variable {M : Motion} {L d m K : ℝ}

theorem repeatStep_move (h : M.IsMove) (L : ℝ) (n) :
    (repeatStep M L n).IsMove := by
  induction n with
  | zero => exact Motion.refl_isMove
  | succ n ih => exact ih.trans (h.dilate _)

theorem gev_dilate (h : M.IsGevrey) (hL : L ≠ 0) :
    (M.dilate L).IsGevrey := by
  intro p
  unfold Function.uncurry
  simp only [M.dilate_apply hL]
  exact gevreyAt_const.smul ((gevreyAt_fst.prodMk (gevreyAt_const.smul gevreyAt_snd)).post (h _))

theorem repeatStep_gev (h : M.IsGevrey) (hL : L ≠ 0) (n) :
    (repeatStep M L n).IsGevrey := by
  induction n with
  | zero => exact fun _ => gevreyAt_snd
  | succ n ih => exact ih.trans (gev_dilate h (pow_ne_zero _ hL))

theorem repeatStep_supp (h : M.SupportedIn (Metric.closedBall 0 (6 * L))) (hL : 1 ≤ L) (n) :
    (repeatStep M L n).SupportedIn (Metric.closedBall 0 (6 * L ^ n)) := by
  induction n with
  | zero => exact Motion.supportedIn_refl
  | succ _ ih => exact roll_step_supp hL (by norm_num) ih h

theorem normed_repeatStep (hL : L ≠ 0) (n) :
    Flux.next (repeatStep M L n) (L ^ n) = (Flux.next M L)^[n] := by
  funext x
  rw [Flux.next, repeatStep_one M L 1 n, Flux.rollPlain_eq hL, inv_smul_smul₀ (pow_ne_zero _ hL)]

/-- Paired Warp bounds and an invariant set with known rates. -/
structure Charge (M : Motion) (L d m K : ℝ) (S : Set R3) : Prop where
  scale : 1 ≤ L
  maps : MapsTo (Flux.next M L) S S
  warp (x : R3) : ∃ l v : ℝ, l ≤ m ∧ v ≤ m ∧ l * v = m * d ∧
    (x ∈ S → l = m ∧ v = d) ∧ M.Warp 1 x K l v

namespace Charge
variable {S : Set R3} (h : Charge M L d m K S)
include h

theorem pos : 0 < L := one_pos.trans_le h.scale

theorem congr {G : Motion} (e : M 1 = G 1) : Charge G L d m K S where
  scale := h.scale
  maps := by unfold Flux.next; rw [← e]; exact h.maps
  warp x := by
    obtain ⟨_, _, h₁, h₂, h₃, h₄, hw⟩ := h.warp x
    exact ⟨_, _, h₁, h₂, h₃, h₄, hw.congr e⟩

theorem post {N : Motion} {L' d' m' K' : ℝ} (g : Charge N L' d' m' K' S) :
    Charge (M.trans (N.dilate L)) (L * L') (d * d') (m * m') (K * K') S where
  scale := one_le_mul_of_one_le_of_one_le h.scale g.scale
  maps := by
    intro x hx
    rw [Flux.next, Motion.trans_apply, N.dilate_apply h.pos.ne',
      mul_inv_rev, smul_smul, inv_mul_cancel_right₀ h.pos.ne']
    exact g.maps (h.maps hx)
  warp x := by
    obtain ⟨l, v, h₁, h₂, h₃, h₄, w⟩ := h.warp x
    obtain ⟨l', v', g₁, g₂, g₃, g₄, w'⟩ := g.warp (Flux.next M L x)
    have wd := w'.dilate le_rfl h.pos.ne'
      (by rw [abs_of_pos (inv_pos.mpr h.pos)]; exact inv_le_one_of_one_le₀ h.scale)
    rw [Flux.next, smul_inv_smul₀ h.pos.ne', mul_one] at wd
    have hm := w.pos_l.le.trans h₁
    refine ⟨l * l', v * v', mul_le_mul h₁ g₁ w'.pos_l.le hm, mul_le_mul h₂ g₂ w'.pos_n.le hm,
      by rw [mul_mul_mul_comm, h₃, g₃, mul_mul_mul_comm m],
      ?_, w.trans wd⟩
    intro hx
    simp [(h₄ hx).1, (h₄ hx).2, (g₄ (h.maps hx)).1, (g₄ (h.maps hx)).2]

theorem ortho (O : R3 ≃ₗᵢ[ℝ] R3) (ho : MapsTo O S S) (ho' : MapsTo O.symm S S) :
    Charge (M.conjOrtho O) L d m K S where
  scale := h.scale
  maps := by
    intro x hx
    have he := ho (h.maps (ho' hx))
    rw [Flux.next, map_smul] at he
    exact he
  warp x := by
    obtain ⟨_, _, h₁, h₂, h₃, h₄, w⟩ := h.warp (O.symm x)
    exact ⟨_, _, h₁, h₂, h₃, fun hx => h₄ (ho' hx), by simpa using w.conjOrtho O⟩

omit h in
theorem many (M : ℕ → Motion) (hm : ∀ i, Charge (M i) L d m K S) (n : ℕ) :
    Charge (Motion.endpoints (fun i => (M i).dilate (L ^ i)) n)
      (L ^ n) (d ^ n) (m ^ n) (K ^ n) S := by
  induction n with
  | zero =>
    simp only [Motion.endpoints, pow_zero]
    exact ⟨le_rfl, fun x hx => by simpa [Flux.next], fun x =>
      ⟨1, 1, le_rfl, le_rfl, rfl, fun _ => ⟨rfl, rfl⟩, Motion.tame_refl 1 x⟩⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    exact (ih.post (hm n)).congr rfl

end Charge

variable {x : R3} {K' : ℝ}
open Metric

theorem distortion_near (h : M.Warp 1 x K m d) (hk : K < K') :
    ∀ᶠ y in 𝓝 x, M.Distortion 1 y K' m d := by
  have hm := mul_lt_mul_of_pos_right hk h.pos_l
  have hd := mul_lt_mul_of_pos_right hk h.pos_n
  have hi := one_div_lt_one_div_of_lt h.pos_mul hm
  rw [one_div, one_div] at hi
  filter_upwards [closedBall_mem_nhds x (sub_pos.mpr hi)] with y hy
  have he : closedBall y (K' * m)⁻¹ ⊆ closedBall x (K * m)⁻¹ :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
  exact h.fwd.move h.pos_mul hm.le hd.le he

theorem warp_near (h : M.Warp 1 x K m d) (hk : K < K') :
    ∀ᶠ y in 𝓝 x, M.Warp 1 y K' m d := by
  filter_upwards [distortion_near h hk,
    (M.diff 1 x).continuousAt.eventually (distortion_near h.symm hk)] with y h₁ h₂
  exact ⟨h.one_le.trans hk.le, h.one_le_l, h.one_le_n, h₁, h₂⟩

end

/-! ## Powering the two-room model -/

namespace Seed
variable (s : Seed)

/-- Centerline of the repeated step. -/
def axis : ℕ → ℝ → R2
  | 0 => fun _ => 0
  | n + 1 => fun z => s.c (s.m ^ n * z) + s.a • axis n z

theorem iterate_wind (n : ℕ) (p : R3) :
    s.wind^[n] p = vec (s.axis n (p 2) 0 + s.a ^ n * p 0)
      (s.axis n (p 2) 1 + s.a ^ n * p 1) (s.m ^ n * p 2) := by
  induction n with
  | zero => apply vec_ext <;> simp [axis]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, s.wind_eq]
    simp [axis, mul_add, pow_succ', add_assoc, mul_assoc]

theorem axis_periodic (n) : Function.Periodic (s.axis n) 1 := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro z
    simp only [axis, ih z, mul_add]
    have hm : s.m ^ n = ((s.d ^ 2) ^ n : ℕ) := by simp [m]
    rw [hm, s.raw.periodic.nat_mul]

theorem axis_gev (n) : LocallyGevrey (s.axis n) := by
  induction n with
  | zero => exact fun _ => gevreyAt_const
  | succ n ih =>
    intro z
    exact ((gevreyAt_const.mul gevreyAt_id).post (s.raw.gev_c _)).add (gevreyAt_const.smul (ih _))

theorem axis_mark (n) : ∀ᶠ z in 𝓝 0, s.axis n z = 0 := by
  induction n with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    have h : Tendsto (s.m ^ n * ·) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_const_nhds (x := s.m ^ n) |>.mul (tendsto_id (α := ℝ) (x := 𝓝 0))
    filter_upwards [ih, h.eventually s.raw.mark] with z h₁ h₂
    simp [axis, h₁, h₂]

theorem axis_bound (n z) : ‖s.axis n z‖ ≤ 0.305 := by
  induction n with
  | zero => norm_num [axis]
  | succ n ih =>
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg s.a_pos.le]
    exact (add_le_add (s.raw.bound _) (mul_le_mul s.a_small ih (by positivity)
      (by norm_num))).trans (by norm_num)

end Seed

@[simp] theorem pole_right : pole 1 = Twin.location true := by
  apply vec_ext <;> norm_num [Twin.location, pole]

theorem locations (b) : ∃ σ, |σ| = 1 ∧ Twin.location b = pole σ := by
  cases b
  · exact ⟨-1, by norm_num, pole_left.symm⟩
  · exact ⟨1, abs_one, pole_right.symm⟩

theorem chart_pair (b) {p} (hp : p ∈ ctube 1 1) : Twin.chart b p ∈ pair room := by
  obtain ⟨σ, hs, e⟩ := locations b
  exact ⟨σ, hs, by rw [Twin.chart, e, add_sub_cancel_left]; exact volumeCoordinates_mem_room hp⟩

theorem spin_pair (θ) : MapsTo (Coil.spin θ) (pair room) (pair room) := by
  rintro x ⟨σ, hs, hx⟩
  refine ⟨_, hs, ?_⟩
  simpa [pole, room] using hx

theorem spin_pair_symm (θ) : MapsTo (Coil.spin θ).symm (pair room) (pair room) := by
  rw [← Coil.spin_neg]
  exact spin_pair _

variable {s : Seed} (T : TwoBridgeRealization s)

theorem TwoBridgeRealization.chart (b n) {p} (hp : p ∈ ctube 1 1) :
    ∀ᶠ q in 𝓝 p, (Flux.next T.M s.L)^[n] (Twin.chart b q) = Twin.chart b (s.wind^[n] q) := by
  induction n generalizing p with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    obtain ⟨σ, hs, e⟩ := locations b
    have hp' : pole σ + p - pole σ ∈ ctube 1 1 := by simpa
    have hc : Continuous s.wind := (gev_coil s.raw.gev_c).continuous
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually (T.setup.step_room hs hp'),
      (hc.continuousAt (x := p)).eventually
        (ih (ctube_mono (by norm_num) (by norm_num) (s.wind_mem hp)))] with q he h
    have hq : Flux.next T.M s.L (Twin.chart b q) = Twin.chart b (s.wind q) := by
      simpa [Twin.chart, e, pole] using he
    rw [Function.iterate_succ_apply, hq, h]
    rfl

/-- A Twin based on a repeated rig, with slack for a halo. -/
structure Power (T : TwoBridgeRealization s) (n : ℕ) (t : Twin) : Prop where
  pos : 0 < n
  d : t.d = s.d ^ n
  b : (t.b : ℝ) = s.b ^ n
  L : (t.L : ℝ) = s.L ^ n
  K : t.K = (2 * s.charge) ^ n
  c : t.c = s.axis n
  motion : t.M = repeatStep T.M s.L n
  slack : ∃ C < t.K, Charge t.M t.L t.d t.m C T.home

structure Ready (s : Seed) (k : ℕ) : Prop where
  clean : (∃ b : ℕ, s.b = b) ∧ (∃ L : ℕ, s.L = L)
  large : k ≤ s.m
  slim : s.b ^ k ≤ s.m
  cheap : (2 * s.charge) ^ k ≤ s.m

theorem Seed.one (s : Seed) : 1 ≤ s.L := le_trans (by norm_num) s.tall

theorem TwoBridgeRealization.power {k} (h : Ready s k) : ∃ n t, Power T n t := by
  obtain ⟨⟨b, hb⟩, ⟨L, hL⟩⟩ := h.clean
  obtain ⟨C, hC, w⟩ := T.setup.paired (T.craft.tracks _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact hn.not_ge hC)
  let t : Twin := ⟨s.d ^ n, b ^ n, L ^ n, (2 * s.charge) ^ n, repeatStep T.M s.L n, s.axis n⟩
  have bd : C * s.charge ^ n < t.K := by
    dsimp [t]
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right hn (pow_pos (one_pos.trans_le s.charge_ge) _)
  refine ⟨n, t, pos, rfl, by simp [t, hb], by simp [t, hL], rfl, rfl, rfl, _, bd, ?_⟩
  have em : (t.m : ℝ) = s.m ^ n := by simp [Twin.m, t, Seed.m, pow_right_comm _ n 2]
  rw [em]
  simp only [t, Nat.cast_pow, ← hL]
  refine ⟨one_le_pow₀ s.one, ?_, ?_⟩
  · rw [normed_repeatStep s.L_pos.ne']
    exact (T.maps_home.mono_right interior_subset).iterate n
  · intro x
    obtain ⟨l, v, h₁, h₂, h₃, h₄, hw⟩ := w n x
    refine ⟨_, _, h₁, h₂, h₃.trans (mul_pow ..), fun hx => h₄ ?_,
      (hw 1).congr (repeatStep_one ..).symm⟩
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact .inl hx
    · exact .inr ⟨_, ⟨hp.1, trivial⟩, rfl⟩

namespace Power
variable {T} {n : ℕ} {t : Twin} (g : Power T n t)
include g
section

theorem m : (t.m : ℝ) = s.m ^ n := by simp [Twin.m, g.d, Seed.m, pow_right_comm _ n 2]

theorem normed_step : Flux.next t.M t.L = (Flux.next T.M s.L)^[n] := by
  rw [g.motion, g.L, normed_repeatStep s.L_pos.ne']

theorem wind (p) : t.wind p = s.wind^[n] p := by
  rw [Twin.wind, g.b, g.d, g.c, s.iterate_wind]
  simp [coil, vec, Seed.a, Seed.m, sq, mul_pow, div_eq_inv_mul, add_comm, inv_pow]

theorem charge : Charge t.M t.L t.d t.m t.K (pair room) := by
  obtain ⟨C, hC, w⟩ := g.slack
  refine ⟨w.scale, ?_, fun x => ?_⟩
  · rw [g.normed_step]
    exact MapsTo.iterate (fun x hx => interior_subset (T.setup.roomNext hx)) _
  · obtain ⟨_, _, a, b, c, d, e⟩ := w.warp x
    exact ⟨_, _, a, b, c, fun hx => d (.inl hx), e.mono hC.le⟩

end

theorem law {k} (h : Ready s k) : t.Law k where
  L_large := by
    have : 10 ≤ (t.L : ℝ) := by
      rw [g.L]; exact s.tall.trans (le_self_pow₀ s.one g.pos.ne')
    exact_mod_cast this
  b_large := by
    have : 100 ≤ (t.b : ℝ) := by
      rw [g.b]
      exact s.raw.b_ge.trans (le_self_pow₀ (le_trans (by norm_num) s.raw.b_ge) g.pos.ne')
    exact_mod_cast this
  scale := by
    have : (t.L : ℝ) ^ 3 = (t.b : ℝ) ^ 2 := by
      rw [g.L, g.b, pow_right_comm, s.scale, pow_right_comm]
    exact_mod_cast this
  d_large := by
    rw [g.d]
    exact s.d_ge.trans (le_self_pow₀ (s.d_ge.trans' (by decide)) g.pos.ne')
  degree := by
    have : (k : ℝ) ≤ t.m := by
      rw [g.m]
      exact h.large.trans (le_self_pow₀ s.m_one g.pos.ne')
    exact_mod_cast this
  b_small := by
    have : (t.b : ℝ) ^ k ≤ t.m := by
      rw [g.m, g.b, pow_right_comm]
      exact pow_le_pow_left₀ (pow_nonneg s.b_pos.le k) h.slim _
    exact_mod_cast this
  K_ge := by rw [g.K]; exact one_le_pow₀ (by linarith [s.charge_ge])
  K_small := by
    rw [g.K, g.m, pow_right_comm]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith [s.charge_ge]) _) h.cheap _
  move := by rw [g.motion]; exact repeatStep_move T.setup.bodyMove.move _ _
  gev := by rw [g.motion]; exact repeatStep_gev T.setup.bodyMove.gev s.L_pos.ne' _
  supp := by
    rw [g.motion, g.L]
    exact repeatStep_supp (T.setup.bodyMove.supp_ball s.L_pos (fun _ => T.setup.norm)) s.one n
  gev_c := by rw [g.c]; exact s.axis_gev n
  periodic := by rw [g.c]; exact s.axis_periodic n
  bound := by rw [g.c]; exact s.axis_bound n
  mark := by rw [g.c]; exact s.axis_mark n
  endpoint b p hp := by
    filter_upwards [T.chart b n hp] with q hq
    rw [g.wind, ← hq, ← g.normed_step, Flux.next, smul_inv_smul₀ g.charge.pos.ne']
  warp θ j x := by
    obtain ⟨_, _, a, b, c, d, e⟩ := (Charge.many
      (fun i => t.M.conjOrtho (Coil.spin (θ i)))
      (fun i => g.charge.ortho _ (spin_pair _) (spin_pair_symm _)) j).warp x
    refine ⟨_, _, a, b, c.trans (mul_pow ..).symm, ?_, fun u => e.congr (Motion.endpoints_const ..)⟩
    rintro i p hp rfl
    exact (d (chart_pair i hp)).1

end Power

theorem ready (k : ℕ) : ∃ s : Seed, Ready s k ∧ s.Violent := by
  obtain ⟨D, hD⟩ := Seed.violent_eventually
  obtain ⟨B, _, hB⟩ := exists_single_vol
  obtain ⟨b, L, -, tall, scale, vol, clean⟩ := exists_scale_pair hB
  let C := Flux.tariff (Flux.diskCost b B)
  obtain ⟨d, odd, hd⟩ := (Nat.frequently_odd.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (max (max 3 (D * b)) (max (k : ℝ) (max (b ^ k) ((2 * C) ^ k))))))).exists
  simp only [max_le_iff] at hd
  obtain ⟨⟨ge, v⟩, large, slim, cheap⟩ := hd
  obtain ⟨c, f, hf⟩ := vol d d odd odd

  let s : Seed := ⟨b, B, L, d, c, f, hf, by exact_mod_cast ge,
    tall, scale⟩
  exact ⟨s, ⟨clean, large.trans s.d_le, slim.trans s.d_le, cheap.trans s.d_le⟩, hD _ v⟩

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
