module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasFogAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasCut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice

/-!
# Gas locality through logarithmic windows

First we give an exponential locality estimate when the two metrics
are identical on the window. This follows by stability against
transport errors (`Bounds.stable`): interpolate between solutions with
a slow log-radial cutoff to get a single step of decay.

Working now in statistical asymptotics, allow the metrics to differ by
negligible amounts, by paying a negligible Lipschitz error after a
cutoff. Finally obtain the same locality for first variations by
taking difference quotients, using the quadratic remainder estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Metric Filter

namespace Fog

variable {B K H R L M δ : ℝ} {x : V 4} {p : V 3} {u : Light}

open ContinuousLinearMap

theorem diff_mul {w : V 4 → ℝ} (hw : DifferentiableAt ℝ w x) (hu : DiffAt u x p) :
    DiffAt (w • u) x p :=
  (hw.comp (x, p) differentiableAt_fst).mul hu

theorem transport_mul (g : Bichar.Met) {w : V 4 → ℝ}
    (hw : DifferentiableAt ℝ w x) (hu : DiffAt u x p) :
    transport g (w • u) x p = w x * transport g u x p +
      (fderiv ℝ w x (rad x • Bichar.tang (g x) p)) * u x p := by
  rw [transport, transport, show Function.uncurry (w • u) =
      (w ∘ Prod.fst) * Function.uncurry u from rfl,
    fderiv_mul (hw.comp (x, p) differentiableAt_fst) hu,
    fderiv_comp _ hw differentiableAt_fst, fderiv_fst, add_apply,
    smul_apply, smul_apply, comp_apply]
  simp
  ring

/-! ## Slow cutoff -/

structure Slow (B K H : ℝ) : Prop where
  pos : 0 < H
  make (L : ℝ) : ∃ w : V 4 → ℝ,
    (∀ x, |w x| ≤ 1) ∧
    (∀ x, ell x = L → w x = 1) ∧
    (∀ x, H ≤ |ell x - L| → x ≠ 0 → w =ᶠ[𝓝 x] 0) ∧
    (∀ x, x ≠ 0 → DifferentiableAt ℝ w x) ∧
    ∀ x v, x ≠ 0 → rad v ≤ B → |fderiv ℝ w x (rad x • v)| ≤ 1 / (2 * K)

private theorem slope {ψ : ℝ → ℝ} {a : ℝ} (hx : x ≠ 0)
    (h : HasDerivAt ψ a (ell x)) (v : V 4) :
    fderiv ℝ (ψ ∘ ell) x (rad x • v) = (dir x ⬝ᵥ v) * a := by
  have hr := (rad_pos_iff.mpr hx).ne'
  rw [(h.hasFDerivAt.comp x ((differentiableAt_rad hx).hasFDerivAt.log hr)).fderiv,
    comp_apply, smul_apply, map_smul (fderiv ℝ rad x), fderiv_rad hx, inv_smul_smul₀ hr]
  rfl

theorem exists_slow (hB : 0 ≤ B) (hK : 0 < K) : ∃ H, Slow B K H := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_deriv le_rfl).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  have hCp : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨T, hT⟩ := exists_gt (B * C * (2 * K))
  have ht : 0 < T := lt_of_le_of_lt (by positivity) hT
  refine ⟨T + 1, by positivity, fun L => ?_⟩
  let ψ (r : ℝ) := b ((r - L) / T)
  let a (r : ℝ) := deriv b ((r - L) / T) / T
  have hd (r) : HasDerivAt ψ (a r) r := by
    have h := ((hb.differentiable one_ne_zero).differentiableAt).hasDerivAt.comp r
      (((hasDerivAt_id' r).sub_const L).div_const T)
    rw [← mul_div_assoc, mul_one] at h
    exact h
  refine ⟨ψ ∘ ell, fun x => (abs_of_nonneg b.nonneg).le.trans b.le_one,
    by simp +contextual [ψ, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)], ?_,
    fun x hx => (hd _).differentiableAt.comp x
      ((contDiffAt_ell hx).differentiableAt one_ne_zero), ?_⟩
  · intro x hl hx
    filter_upwards [((cont_ell hx).sub continuousAt_const).abs.eventually
      (lt_mem_nhds ((lt_add_one T).trans_le hl))] with y hy
    by_contra hn
    have hs : (ell y - L) / T ∈ Function.support (b : ℝ → ℝ) := hn
    rw [b.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos ht,
      div_lt_iff₀ ht, show b.rOut = 1 from rfl, one_mul] at hs
    exact hy.not_gt hs
  · intro x v hx hv
    have hv' : |dir x ⬝ᵥ v| ≤ B := (abs_dotProduct_le ..).trans (by rwa [rad_dir hx, one_mul])
    rw [slope hx (hd _), abs_mul]
    unfold a
    rw [abs_div, abs_of_pos ht, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (mul_le_mul hv' (hC _) (abs_nonneg _) hB) ht.le).trans ?_
    rw [div_le_div_iff₀ ht (by positivity), one_mul]
    exact hT.le

/-! ## Contraction step -/

variable {d d' : Seed}

/-- Output estimates, with metrics agreeing on a window and a uniform
trace error there. -/
structure Twin (K L R δ : ℝ) (d d' : Seed) : Prop where
  bounds : Bounds 1 0 d K
  bounds' : Bounds 1 0 d' K
  nonneg : 0 ≤ δ
  metric (x : V 4) : x ≠ 0 → |ell x - L| < R → d.1 x = d'.1 x
  trace (y p : V 3) : y ≠ 0 → |ell y - L| < R → rad p = 1 →
    |(d.2 ^ 2) y p - (d'.2 ^ 2) y p| ≤ δ

def Gap (d d' : Seed) (x : V 4) (M : ℝ) : Prop :=
  (∀ p, |(output 1 d).1 x p - (output 1 d').1 x p| ≤ M) ∧
    ‖stressSeed d x - stressSeed d' x‖ ≤ M

theorem Gap.mono {N : ℝ} (h : Gap d d' x M) (hle : M ≤ N) : Gap d d' x N :=
  ⟨fun _ => (h.1 _).trans hle, h.2.trans hle⟩

namespace Twin

variable (h : Twin K L R δ d d')
include h

theorem initial (x : V 4) : Gap d d' x (2 * K) := by
  rw [two_mul]
  exact ⟨fun p => (abs_sub ..).trans (add_le_add
    (PhaseBall.abs_le h.bounds.bound.1) (PhaseBall.abs_le h.bounds'.bound.1)),
    (norm_sub_le ..).trans (add_le_add
      (CdBall.eval h.bounds.bound.2 _) (CdBall.eval h.bounds'.bound.2 _))⟩

/-- Improve the estimate at one point while spending H of log margin.
The approximate solution is u minus z below: u is d' light, v
is d light, and z cuts off u minus v inside the agreement window. -/
theorem step (hb : SpeedLimit B d'.1) (hs : Slow B K H) (hm : 0 ≤ M)
    (hx : x ≠ 0) (hl : |ell x - L| + H ≤ R)
    (hg : ∀ y, y ≠ 0 → |ell y - ell x| < H → Gap d d' y M) :
    Gap d d' x (K * δ + M / 2) := by
  let u := (output 1 d').1
  let v := (output 1 d).1
  have hu : Sol d'.1 (d'.2 ^ 2) u := bounds_sol h.bounds'
  have hv : Sol d.1 (d.2 ^ 2) v := bounds_sol h.bounds
  have hu' := reading hu
  have hv' := reading hv
  have hinner {t} (ht : |t - ell x| < H) : |t - L| < R :=
    (abs_sub_le t (ell x) L).trans_lt (by linarith only [ht, hl])
  have hK := h.bounds.pos
  obtain ⟨w, hw₁, hcenter, hoff, hd, hder⟩ := hs.make (ell x)
  let z := w • (u - v)
  have dz (y p) (hy : y ≠ 0) (hp : rad p = 1) : DiffAt z y p :=
    diff_mul (hd y hy) ((hu'.diff _ _ hy hp).sub (hv'.diff _ _ hy hp))
  let ε := δ + 1 / (2 * K) * M
  have hδ : δ ≤ ε := le_add_of_nonneg_right (by positivity)
  have he := h.nonneg.trans hδ
  have ha : Approx d'.1 (d'.2 ^ 2) (u - z) ε := by
    have zb (y p) : |z y p| ≤ |v y p - u y p| := by
      change |w y * (u y p - v y p)| ≤ _
      rw [abs_mul, abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ _)
    refine ⟨he, ?_, fun _ _ hy hp => (hu'.diff _ _ hy hp).sub (dz _ _ hy hp), ?_, ?_, ?_⟩
    · intro y _
      have hu := hu.phase.profile y
      exact hu.sub ((hu.sub (hv.phase.profile y)).smul _)
    · exact ⟨K + 2 * K, fun y _ p _ => (abs_sub ..).trans (add_le_add
        (PhaseBall.abs_le h.bounds'.bound.1) ((zb _ _).trans ((h.initial y).1 p)))⟩
    · intro y p hy hp
      rw [← hu.trace y, Pi.sub_apply, Pi.sub_apply, sub_right_comm, sub_self, zero_sub, abs_neg]
      rcases lt_or_ge (|ell y - ell x|) H with ht|ht
      · refine (zb _ _).trans (le_trans ?_ hδ)
        rw [hv.trace, hu.trace]
        exact h.trace y p hy (hinner ht) hp
      · have ht' : H ≤ |ell (tx 0 y) - ell x| := by simpa [ell, rad_launch] using ht
        simpa [z, (hoff _ ht' (launch_ne.mpr hy)).eq_of_nhds] using he
    · intro y p hy hp
      have du := hu'.diff y p hy hp
      have dv := hv'.diff y p hy hp
      have tu : transport (met d'.1) u y p = 0 := hu'.forced y p hy hp
      rw [transport_sub _ du (dz y p hy hp), tu, zero_sub, abs_neg]
      rcases lt_or_ge (|ell y - ell x|) H with ht|ht
      · have hm : d.1 =ᶠ[𝓝 y] d'.1 := by
          filter_upwards [eventually_ne_nhds hy,
            ((cont_ell hy).sub continuousAt_const).abs.eventually (gt_mem_nhds (hinner ht))]
          exact h.metric
        have tv : transport (met d'.1) v y p = 0 :=
          (transport_germ (met_germ hm.symm) (.refl ..) p).trans (hv'.forced y p hy hp)
        have ds : DiffAt (u - v) y p := du.sub dv
        unfold z
        rw [transport_mul _ (hd y hy) ds, transport_sub _ du dv, tu, tv, sub_self,
          mul_zero, zero_add, abs_mul, Pi.sub_apply, Pi.sub_apply, abs_sub_comm]
        exact (mul_le_mul (hder y _ hy (hb.bound y p hy hp)) ((hg y hy ht).1 p)
          (abs_nonneg _) (by positivity)).trans (le_add_of_nonneg_left h.nonneg)
      · have hz : z =ᶠ[𝓝 y] 0 := by
          filter_upwards [hoff y ht hy] with _ hy
          simp [z, hy]
        rwa [transport_quiet _ hz, abs_zero]
  have eq : (u - z) x = v x := by simp [z, hcenter x rfl]
  have hm := h.metric x hx (hinner (by simpa using hs.pos))
  obtain ⟨hu, hv⟩ := h.bounds'.stable ha x hx
  rw [stress_congr hm.symm eq] at hv
  simp only [eq] at hu
  rw [show K * δ + M / 2 = K * ε by unfold ε; field_simp]
  exact ⟨hu, hv⟩

theorem iterate (hb : SpeedLimit B d'.1) (hs : Slow B K H)
    (n : ℕ) (hx : x ≠ 0) (hl : |ell x - L| + n * H ≤ R) :
    Gap d d' x (2 * K * δ + 2 * K * (2 ^ n)⁻¹) := by
  have hK := h.bounds.pos
  have hδ := h.nonneg
  induction n generalizing x with
  | zero => exact (h.initial x).mono (by simpa using mul_nonneg (by positivity) hδ)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hl
    rw [show 2 * K * δ + 2 * K * (2 ^ n.succ)⁻¹ = K * δ + (2 * K * δ + 2 * K * (2 ^ n)⁻¹) / 2 by
      rw [pow_succ, mul_inv]; ring]
    refine h.step hb hs (by positivity) hx
      (by linarith only [hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.pos.le]) ?_
    exact fun y hy ht => ih hy (by linarith only [ht, hl, abs_sub_le (ell y) (ell x) L])

theorem center (hb : SpeedLimit B d'.1) (hs : Slow B K H)
    (hx : x ≠ 0) (he : ell x = L) (hr : 0 ≤ R) :
    ‖stressSeed d x - stressSeed d' x‖ ≤
      2 * K * δ + 4 * K * Real.exp (-(Real.log 2 / H) * R) := by
  have hK := h.bounds.pos
  let n := ⌊R / H⌋₊
  have hn : (n : ℝ) ≤ R / H := Nat.floor_le (div_nonneg hr hs.pos.le)
  refine (h.iterate hb hs n hx (by simpa [he] using (le_div_iff₀ hs.pos).mp hn)).2.trans ?_
  have hu : R / H ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have he' : ((2 : ℝ) ^ n)⁻¹ ≤ 2 * Real.exp (-(Real.log 2 / H) * R) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp,
      show -(Real.log 2 / H) * R = -(R / H * Real.log 2) by ring]
    linarith only [mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 2 * K by positivity)]

end Twin

/-! ## Uniformity near a reef -/

variable {S : Set Seed}

abbrev near (S : Set Seed) (η : ℝ) := tube 1 8 S η

structure Coat (S : Set Seed) (η B K : ℝ) : Prop where
  pos : 0 < η
  nonneg : 0 ≤ B
  speed ⦃d : Seed⦄ : d ∈ near S η → SpeedLimit B d.1
  uni : Uniform 1 0 (near S η) K

theorem near_mono {η ε : ℝ} (h : η ≤ ε) : near S η ⊆ near S ε :=
  fun _ ⟨a, ha, hd⟩ => ⟨a, ha, srcG_valid.mono hd h⟩

theorem near_near {η : ℝ} (hd : d ∈ near S (η / 2)) (he : srcG 1 8 (d' - d) (η / 2)) :
    d' ∈ near S η := by
  obtain ⟨a, ha, h⟩ := hd
  exact ⟨a, ha, by simpa only [sub_add_sub_cancel, add_halves] using srcG_valid.add he h⟩

theorem coat [StabilityAPI] (h : Reef 0 S) : ∃ η B K, Coat S η B K := by
  obtain ⟨ε, hε, C, hu⟩ := h.uniform
  obtain ⟨N, hN, hp, ht⟩ := exists_large_scale
  have hb : Ev (∀ d ∈ near S N⁻¹, SpeedLimit N d.1) := by
    refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
    change Ev (∃ a ∈ S, srcG 1 8 (d - a) N⁻¹) at hd
    obtain ⟨a, ha⟩ := ev_exists.mp hd
    obtain ⟨ha, he⟩ := ev_and.mp ha
    have hg := (h ha).of_close ⟨_, he, Budget.little_base.mpr ht⟩
    exact modeled_speed (hg.modeled.mono fun _ => Damping.Gentle.base) hN
  apply ev_const.mp
  filter_upwards [hb, hp] with _ hb hp
  exact ⟨min N⁻¹ ε, N, C, lt_min (inv_pos.mpr hp) hε, hp.le,
    fun d hd => hb d (near_mono (min_le_left ..) hd),
    hu.subset (near_mono (min_le_right ..))⟩

theorem reef_src {k : ℕ} (h : Reef k S) : ∃ C, ∀ d ∈ S, srcG 1 (k + 8) d C := by
  obtain ⟨N, hN, _, _⟩ := exists_large_scale
  have hb : Ev (∀ d ∈ S, srcG 1 (k + 8) d N) := by
    refine ev_forall.mpr fun _ => ev_imp.mpr fun hd => ?_
    obtain ⟨C, _, hc⟩ := srcG_valid.evValid.bound_iff.mp (h hd).src
    simp only [abs_one, mul_one] at hc
    exact filter_all _ => srcG_valid.mono ¡hc ¡(hN C)
  exact ev_const.mp (filter_all _ => ⟨N, ¡hb⟩)

end Fog

/-! ## Statistical asymptotics -/

open Stat

namespace Fog

variable {a b : Hy ℝ}

theorem sharp_old (ha : Std 2 a) : a ≲[sharp] 1 :=
  sharp.bound_one.mpr <| Budget.ok_level_iff.mpr ⟨_, ha.map abs, .of_forall le_rfl⟩

theorem strict_lt {p : Budget} (h : a ≺[p] b) (hp : Ev (0 < b)) : Ev (a < b) := by
  by_contra he
  exact h (.of_le (hp.mono le_of_lt) ((ev_not.mpr he).mono not_lt.mp))

theorem tiny_tri {E : Type*} [SeminormedAddCommGroup E] [Freq] {x y z : Hy E}
    (h : Tiny ‖x - y‖) (h' : Tiny ‖y - z‖) : Tiny ‖x - z‖ :=
  (h.add h').of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)))

variable [Freq]

theorem poly_old [Later] (ha : Std 2 a) : a ≲[poly] 1 :=
  (sharp_old ha).mono (sharp_le.trans subpow_le_poly)

theorem tame_old [Later] (ha : Std 2 a) (hp : Ev (0 < a)) : Tame a := by
  refine ⟨poly_old ha, ?_⟩
  have h := poly_old (ha.map (·⁻¹))
  fgrow [h, hp]

variable {L R H : Hy ℝ}

theorem exp_tiny (hp : Ev (0 < R)) (hr : Real.log Freq.N ≺[sharp] R)
    (ho : Std 2 H) (hh : Ev (0 < H)) :
    Tiny (Real.exp (-(Real.log 2 / H) * (R / 2))) := by
  refine tiny_iff.mpr fun m => ?_
  let c : Hy ℝ := Real.log 2 / H / 2
  have co : Std 2 c := ho.map (fun t => Real.log 2 / t / 2)
  have cp : Ev (0 < c) := by
    filter_upwards [hh] with _ hh
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold c
    positivity
  have hm : (m : ℝ) * Real.log Freq.N ≺[sharp] c * R := by
    fgrow [hr, sharp_old (co.map (·⁻¹)), cp]
  filter_upwards [strict_lt hm (cp.and hp |>.mono fun h => mul_pos h.1 h.2),
    Freq.huge.pos] with _ hm hn
  rw [abs_of_pos (Real.exp_pos _), ← Real.log_lt_log_iff (by positivity) one_pos,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_one]
  unfold c at hm
  linarith only [hm]

theorem wide (hp : Ev (0 < R)) (hr : Real.log Freq.N ≺[sharp] R) : Ev (2 ≤ R) :=
  (((Freq.huge.log 2 (.const _)).and (strict_lt hr hp)).mono fun h => (h.1.trans h.2).le)

/-! ## Window cutoff -/

def mask (l r : ℝ) : V 4 → ℝ := up (l - r) * down (l + r - 1)

omit [Freq] in
theorem mask_one {l r : ℝ} {x : V 4} (hx : x ≠ 0) (hr : 2 ≤ r)
    (hl : |ell x - l| < r / 2) : mask l r x = 1 := by
  obtain ⟨_, _⟩ := abs_lt.mp hl
  rw [mask, Pi.mul_apply, up_right hx (by linarith), down_left hx (by linarith), one_mul]

omit [Freq] in
theorem mask_support {l r : ℝ} {x : V 4} (h : mask l r x ≠ 0) :
    x ≠ 0 ∧ |ell x - l| ≤ r := by
  have hx : x ≠ 0 := by rintro rfl; simp [mask] at h
  refine ⟨hx, abs_le.mpr ⟨?_, ?_⟩⟩
  · by_contra! he
    simp [mask, up_left (L := l - r) hx (by linarith)] at h
  · by_contra! he
    simp [mask, down_right (L := l + r - 1) hx (by linarith)] at h

theorem mask_reg (L R : Hy ℝ) : CReg (mask L R) := by
  refine CNice.of_cdGauge fun k => ?_
  obtain ⟨_, _, hu⟩ := up_cost k
  obtain ⟨_, _, hd⟩ := down_cost k
  exact ⟨_, .of_forall ((hu _).smul (hd _)), .const _⟩

variable {d d' : Hy Seed}

theorem patch_tiny (h : FogNear L R d d') (hd : CReg d.1) (hd' : CReg d'.1) :
    ∃ r : Hy ℝ, Tiny r ∧ Ev (CdBall 8 (mask L R • (d.1 - d'.1)) r) := by
  have hm := mask_reg L R
  have hc : CReg (mask L R • (d.1 - d'.1)) := by
    simpa only [one_mul] using! hm.smul (hd.sub hd')
  suffices hval : ∀ x : Hy (V 4), Tiny ‖(mask L R • (d.1 - d'.1)) x‖ by
    obtain ⟨r, hr, ht⟩ := hc.cdGauge_small hval 8
    exact ⟨r, ht, hr⟩
  intro x
  simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
  by_cases hz : Ev (mask L R x ≠ 0)
  · obtain ⟨hx, hl⟩ := ev_and.mp (hz.mono fun hz => mask_support hz)
    exact (h.metric x hx hl).mul_left (hm.val x)
  · exact Tiny.of_zero ((ev_not.mpr hz).mono fun he => by simp [not_not.mp he])

theorem launch_val (hd : FogDir d) (y p : Hy (V 3)) : d.2 y p ≲[poly] 1 := by
  obtain ⟨a, ha, hb⟩ := hd.cost
  refine (Budget.Bound.of_abs_le ?_).trans hb
  exact ha.mono fun ha => (PhaseBall.abs_le ha.2).trans (le_abs_self _)

theorem trace_tiny (h : FogNear L R d d') (hd : FogDir d) (hd' : FogDir d') :
    ∃ δ : Hy ℝ, Tiny δ ∧ Ev (0 < δ) ∧ Ev (∀ y p, y ≠ 0 → |ell y - L| ≤ R →
      |(d.2 ^ 2) y p - (d'.2 ^ 2) y p| ≤ δ) := by
  have ht (y p : Hy (V 3)) (hy : Ev (y ≠ 0 ∧ |ell y - L| ≤ R)) :
      Tiny ((d.2 ^ 2) y p - (d'.2 ^ 2) y p) := by
    simp only [Pi.pow_apply, sq_sub_sq]
    exact (h.launch y p (ev_and.mp hy).1 (ev_and.mp hy).2).mul_left
      ((launch_val hd y p).add (launch_val hd' y p))
  obtain ⟨δ, hδ, hp, hb⟩ := poly.uniform_little
    (fun z : V 3 × V 3 => z.1 ≠ 0 ∧ |ell z.1 - L| ≤ R)
    (fun z => (d.2 ^ 2) z.1 z.2 - (d'.2 ^ 2) z.1 z.2) (fun _ => 1)
    (fun z hz => (ht z.1 z.2 hz).little)
  simp only [abs_one, mul_one] at hb
  exact ⟨δ, hδ, hp, hb.mono fun hb y p hy hr => hb (y, p) ⟨hy, hr⟩⟩

/-- Level-two constants for the neighborhood and exponential estimate. -/
structure Kit (S : Hy (Set Seed)) (η B K H : Hy ℝ) : Prop where
  old_eta : Std 2 η
  old_K : Std 2 K
  old_H : Std 2 H
  coat : Ev (Coat S η B K)
  slow : Ev (Slow B K H)

variable {S : Hy (Set Seed)} {η B K : Hy ℝ} {x : Hy (V 4)}

omit [Freq] in
theorem kit [StabilityAPI] (ho : Std 2 S) (h : Ev (Reef 0 S)) :
    ∃ η B K H, Kit S η B K H := by
  obtain ⟨z, hz, hc⟩ := (ho.map (fun s (z : ℝ × ℝ × ℝ) =>
    Coat s z.1 z.2.1 z.2.2)).ev_exists.mp (h.mono fun h =>
      let ⟨η, B, K, hc⟩ := coat h
      ⟨(η, B, K), hc⟩)
  obtain ⟨H, hH, hs⟩ := (hz.map (fun z => Slow z.2.1 z.2.2)).ev_exists.mp
    (hc.mono fun hc => exists_slow hc.nonneg hc.uni.pos)
  exact ⟨z.1, z.2.1, z.2.2, H, hz.map Prod.fst, hz.map (fun z => z.2.2), hH, hc, hs⟩

structure Ready (S : Hy (Set Seed)) (η : Hy ℝ) (d : Hy Seed) : Prop extends FogDir d where
  small : Ev (d ∈ near S (η / 2))

namespace Kit

variable (hk : Kit S η B K H)
include hk

omit [Freq] in
theorem eta_pos : Ev (0 < η) := hk.coat.mono fun h => h.pos

theorem member (hd : Ready S η d) : Ev (d ∈ near S η) :=
  filter_all _ => near_mono (half_lt_self ¡hk.eta_pos).le ¡hd.small

variable [Later]

/-- Locally the two backgrounds agree up to Tiny. Replace d by c
(below) at a negligible cost so that its metric exactly agrees
with that of d' locally. Then apply exponential locality. -/
theorem compare (hx : Ev (x ≠ 0)) (hp : Ev (0 < R)) (hr : Real.log Freq.N ≺[sharp] R)
    (hd : Ready S η d) (hd' : Ready S η d') (h : FogNear (ell x) R d d') :
    Tiny ‖stressSeed d x - stressSeed d' x‖ := by
  have hw := wide hp hr
  obtain ⟨δ, hδ, hpos, htr⟩ := trace_tiny h hd.toFogDir hd'.toFogDir
  obtain ⟨r, ht, hcut⟩ := patch_tiny h hd.reg hd'.reg
  have heta := hk.eta_pos.mono fun h => half_pos h
  have hsmall := strict_lt (ht.rel (tame_old (hk.old_eta.map (· / 2)) heta)) heta
  let c : Hy Seed := (d.1 - mask (ell x) R • (d.1 - d'.1), d.2)
  have hdc : Ev (srcG 1 8 (d - c) r) := by
    filter_upwards [hcut] with _ hcut
    change CdBall _ (d - c).1 _ ∧ phaseGauge _ _ (d - c).2 _
    refine ⟨?_, ?_⟩
    · simpa [c] using hcut
    · simp only [c, Prod.snd_sub, sub_self]
      exact phaseGauge_valid.zero_of_nonneg hcut.nonneg
  have hc : Ev (c ∈ near S η) := by
    filter_upwards [hdc, hd.small, hsmall] with _ hdc hd hr
    have hcd : srcG 1 8 (c - d) r := by simpa using srcG_valid.neg hdc
    exact near_near hd (srcG_valid.mono hcd hr.le)
  have htw : Ev (Twin K (ell x) (R / 2) δ c d') := by
    filter_upwards [hc, hk.member hd', hk.coat, hpos, htr, hw]
      with _ hc hd' hk hpos htr hw
    refine ⟨hk.uni.single hc, hk.uni.single hd', hpos.le, ?_, ?_⟩
    · intro y hy hl
      simp [c, mask_one hy hw hl]
    · intro y p hy hl _
      exact htr y p hy (by linarith only [hl, hw])
  refine tiny_tri (y := stressSeed c x) ?_ ?_
  · refine (ht.mul_left (poly_old hk.old_K)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [hk.coat, hc, hk.member hd, hdc] with _ hk hc hd hdc
    have hb := (hk.uni.pair hc hd).lip (srcG_lower (by decide) hdc)
    exact CdBall.eval hb.2 x
  · have he := exp_tiny hp hr hk.old_H (hk.slow.mono fun hs => hs.pos)
    refine ((hδ.mul_left (poly_old (hk.old_K.map (2 * ·)))).add
      (he.mul_left (poly_old (hk.old_K.map (4 * ·))))).of_bound
      (.of_le (.of_forall (norm_nonneg _)) ?_)
    exact filter_all _ =>
      (¡htw).center ((¡hk.coat).speed ¡(hk.member hd')) ¡hk.slow ¡hx rfl (half_pos ¡hp).le

end Kit

/-! ## Secants -/

variable {e e' : Hy Seed}

theorem fog_add (hd : FogNear L R d d') (he : FogNear L R e e') :
    FogNear L R (d + e) (d' + e') where
  metric x hx hr := by
    refine ((hd.metric x hx hr).add (he.metric x hx hr)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
    simp only [Prod.fst_add, Pi.add_apply, add_sub_add_comm]
    exact norm_add_le ..
  launch y p hy hr := by
    simpa only [Prod.snd_add, Pi.add_apply, add_sub_add_comm] using
      (hd.launch y p hy hr).add (he.launch y p hy hr)

theorem fog_smul (hd : FogNear L R d d') (ha : a ≲[poly] 1) :
    FogNear L R (a • d) (a • d') where
  metric x hx hr := by
    simp only [Prod.smul_fst, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (hd.metric x hx hr).mul_left (by fgrow [ha])
  launch y p hy hr := by
    simpa only [Prod.smul_snd, Pi.smul_apply, mul_sub, smul_eq_mul] using
      (hd.launch y p hy hr).mul_left ha

theorem dir_add (hd : FogDir d) (he : FogDir e) : FogDir (d + e) where
  cost := srcG_valid.evValid.add hd.cost he.cost
  reg := hd.reg.add he.reg

theorem dir_smul (hd : FogDir d) (ha : a ≲[poly] 1) : FogDir (a • d) where
  cost := by simpa only [one_mul] using srcG_valid.evValid.smul ha hd.cost
  reg := by simpa only [one_mul, Prod.smul_fst] using hd.reg.const_smul ha

theorem attenuate (he : FogDir e) (he' : FogDir e') (ha : Tame a) (hp : Ev (0 < a)) :
    ∃ τ : Hy ℝ, Tame τ ∧ Ev (srcG 1 8 (τ • e) a) ∧ Ev (srcG 1 8 (τ • e') a) := by
  obtain ⟨r, hb, hr⟩ := he.cost
  obtain ⟨s, hc, hs⟩ := he'.cost
  let t : Hy ℝ := 1 + r + s
  have hle : Ev (1 ≤ t ∧ r ≤ t ∧ s ≤ t) := by
    filter_upwards [hb, hc] with _ hb hc
    have := srcG_valid.nonneg hb
    have := srcG_valid.nonneg hc
    unfold t
    constructor
    · linarith
    · constructor <;> linarith
  have ht : Tame t := ⟨((.refl _ : (1 ≲[poly] 1)).add hr).add hs,
    .of_le (.of_forall zero_le_one) (hle.mono fun h => h.1)⟩
  refine ⟨_, ha.div ht, ev_and.mp ?_⟩
  filter_upwards [hp, hb, hc, hle] with _ hp hb hc hle
  have ht := one_pos.trans_le hle.1
  have heq : |a / t| * t = a := by rw [abs_of_pos (div_pos hp ht), div_mul_cancel₀ _ ht.ne']
  exact ⟨srcG_valid.mono (srcG_valid.smul _ (srcG_valid.mono hb hle.2.1)) heq.le,
    srcG_valid.mono (srcG_valid.smul _ (srcG_valid.mono hc hle.2.2)) heq.le⟩

structure Here (S : Hy (Set Seed)) (d : Hy Seed) : Prop extends FogDir d where
  mem : Ev (d ∈ S)

namespace Kit

variable (hk : Kit S η B K H)
include hk

theorem ready (hd : Here S d) : Ready S η d :=
  ⟨hd.toFogDir, filter_all _ => subset_tube (half_pos ¡hk.eta_pos).le ¡hd.mem⟩

theorem lin_smul (hd : Here S d) (he : FogDir e) (t : Hy ℝ) :
    Ev (dStressSeed d (t • e) = t • dStressSeed d e) := by
  filter_upwards [hk.coat, hk.member (hk.ready hd), he.cost.mem] with _ hk hd he
  exact congrArg Prod.snd ((hk.uni.single hd).law.smul he t)

variable [Later]

theorem perturb (hd : Here S d) (he : FogDir e) (hc : Ev (srcG 1 8 e (η / 2)))
    (ha : Ev (a ∈ Icc (0:ℝ) 1)) (ht : Tame a) (x : Hy (V 4)) :
    Ready S η (d + a • e) ∧
      ‖stressSeed (d + a • e) x - stressSeed d x - a • dStressSeed d e x‖ ≲ₛ a ^ 2 := by
  have hb : Ev (srcG 1 8 (a • e) (a * (η / 2))) := by
    filter_upwards [ha, hc] with _ ha hc
    simpa only [abs_of_nonneg ha.1] using srcG_valid.smul a hc
  have hr : Ready S η (d + a • e) := by
    refine ⟨dir_add hd.toFogDir (dir_smul he ht.1), ?_⟩
    exact filter_all _ => add_mem_tube ¡hd.mem (srcG_valid.mono ¡hb
      (mul_le_of_le_one_left (half_pos ¡hk.eta_pos).le (¡ha).2))
  refine ⟨hr, ?_⟩
  have hk' := (sharp_old hk.old_K).mono sharp_le
  have he' := (sharp_old (hk.old_eta.map (· / 2))).mono sharp_le
  have hbd : K * (a * (η / 2)) ^ 2 ≲ₛ a ^ 2 := by fgrow [hk', he']
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hbd
  filter_upwards [hb, hk.coat, hk.member (hk.ready hd), hk.member hr, hk.lin_smul hd he a]
    with _ hb hk hd hr hl
  have hq := (hk.uni.pair hd hr).quad
    (by simpa using srcG_lower (by decide : 0 + 3 ≤ 8) hb)
  rw [add_sub_cancel_left] at hq
  have heq : a • dStressSeed d e x = dStressSeed d (a • e) x := congrFun hl.symm x
  rw [heq]
  exact CdBall.eval hq.2 x

end Kit

omit [Freq] in
private theorem triangle {E : Type*} [NormedAddCommGroup E]
    (v w x y z t : E) :
    ‖z - t‖ ≤ ‖v - x - z‖ + ‖w - y - t‖ + ‖v - w‖ + ‖x - y‖ := by
  rw [show z - t = -(v - x - z) + (w - y - t) + (v - w) - (x - y) by abel]
  refine (norm_sub_le ..).trans (add_le_add_left ?_ _)
  refine (norm_add_le ..).trans (add_le_add_left ?_ _)
  simpa only [norm_neg] using norm_add_le (-(v - x - z)) (w - y - t)

namespace Kit

variable [Later] (hk : Kit S η B K H)
    (hx : Ev (x ≠ 0)) (hp : Ev (0 < R)) (hr : Real.log Freq.N ≺[sharp] R)
    (hd : Here S d) (hd' : Here S d') (h : FogNear (ell x) R d d')
include hk hx hp hr hd hd' h

/-- After scaling down the directions, test secants at t = N⁻ᵏ
for any standard k. Secant numerator differences are Tiny; remainder
terms are subpower times t². -/
theorem compare_small
    (he : FogDir e) (he' : FogDir e') (heq : FogNear (ell x) R e e')
    (hc : Ev (srcG 1 8 e (η / 2))) (hc' : Ev (srcG 1 8 e' (η / 2))) :
    Tiny ‖dStressSeed d e x - dStressSeed d' e' x‖ := by
  have hn : Freq.N⁻¹ ≺ₛ 1 := by fgrow [Freq.large]
  refine tiny_of_decay hn (.refl _) ?_
  intro k
  simp only [mul_one]
  let t : Hy ℝ := Freq.N⁻¹ ^ k
  have ht : Tame t := Freq.tame.inv.pow k
  have ht' : Ev (t ∈ Icc (0:ℝ) 1) := by
    filter_upwards [Freq.huge.one_lt] with _ hn
    have hp := inv_nonneg.mpr (zero_le_one.trans hn.le)
    exact ⟨pow_nonneg hp _, pow_le_one₀ hp (inv_le_one_of_one_le₀ hn.le)⟩
  obtain ⟨hr₁, h₁⟩ := hk.perturb hd he hc ht' ht x
  obtain ⟨hr₂, h₂⟩ := hk.perturb hd' he' hc' ht' ht x
  have hv := hk.compare hx hp hr hr₁ hr₂ (fog_add h (fog_smul heq ht.1))
  have hu := hk.compare hx hp hr (hk.ready hd) (hk.ready hd') h
  have hb : ‖t • dStressSeed d e x - t • dStressSeed d' e' x‖ ≲ₛ t ^ 2 :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (triangle ..))).trans
      (((h₁.add h₂).add (hv.small (ht.pow 2))).add (hu.small (ht.pow 2)))
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs] at hb
  change _ ≲ₛ t
  fgrow [hb, ht.nz]

theorem compare_lin
    (he : FogDir e) (he' : FogDir e') (heq : FogNear (ell x) R e e') :
    Tiny ‖dStressSeed d e x - dStressSeed d' e' x‖ := by
  have hp' := hk.eta_pos.mono fun h => half_pos h
  obtain ⟨τ, ht, hc, hc'⟩ := attenuate he he' (tame_old (hk.old_eta.map (· / 2)) hp') hp'
  have hu := hk.compare_small hx hp hr hd hd' h (dir_smul he ht.1) (dir_smul he' ht.1)
    (fog_smul heq ht.1) hc hc'
  refine (hu.mul_left (ht.abs.inv.1)).of_eq ?_
  filter_upwards [hk.lin_smul hd he τ, hk.lin_smul hd' he' τ, ht.nz] with _ h h' hn
  rw [h, h', Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    inv_mul_cancel_left₀ (abs_ne_zero.mpr hn)]

end Kit

variable [Later]

theorem here (ho : Std 2 S) (h : ∀ k : ℕ, Ev (Reef k S)) (hd : Ev (d ∈ S)) :
    Here S d := by
  have hb (k : ℕ) : d ≲g[poly, srcG 1 (k + 8)] 1 := by
    obtain ⟨C, hC, hb⟩ := (ho.map (fun s c => ∀ a ∈ s, srcG 1 (k + 8) a c)).ev_exists.mp
      ((h k).mono fun h => reef_src h)
    exact ⟨C, filter_all _ => (¡hb) d ¡hd, poly_old hC⟩
  refine ⟨⟨hb 0, CNice.of_cdGauge ?_⟩, hd⟩
  intro k
  obtain ⟨C, hb, hC⟩ := hb k
  exact ⟨C, hb.mono (fun h => CdBall.lower h.1 (by omega)), hC⟩

theorem together [StabilityAPI] (hd : InReef d) (hd' : InReef d') :
    ∃ S η B K H, Kit S η B K H ∧ Here S d ∧ Here S d' := by
  obtain ⟨S, ho, h, hd⟩ := hd
  obtain ⟨T, ho', h', hd'⟩ := hd'
  have old := ho.map₂ ho' (· ∪ ·)
  have hu (k) : Ev (Reef k (S ∪ T)) :=
    filter_all _ => (¡(h k)).union ¡(h' k)
  obtain ⟨_, _, _, _, hk⟩ := kit old (hu 0)
  exact ⟨_, _, _, _, _, hk, here old hu (hd.mono fun hd => Or.inl hd),
    here old hu (hd'.mono fun hd => Or.inr hd)⟩

end Fog

theorem buildFogTheory [StabilityAPI] : FogTheory where
  stress := by
    intro _ _ _ hx _ hp hr _ _ hd hd' h
    obtain ⟨_, _, _, _, _, hk, hd, hd'⟩ := Fog.together hd hd'
    exact hk.compare hx hp hr (hk.ready hd) (hk.ready hd') h
  d_stress := by
    intro _ _ _ hx _ hp hr _ _ hd hd' h
    obtain ⟨_, _, _, _, _, hk, hd, hd'⟩ := Fog.together hd hd'
    exact hk.compare_lin hx hp hr hd hd' h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Carve.buildFogTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve
