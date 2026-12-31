module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc

/-!
# Nonlinear interpolation for gas smoothing

Here we perform the step from low L² (one metric derivative as input)
to the Sobolev estimates in `SmoothingAPI`. The argument uses

* `Gain` below from velocity averaging,
* the tame and quadratic estimates from the classical theory.

Thus, in contrast to commuting derivatives in the L² estimate,
we interpolate up from the lowest order. At high target band N,
truncate the input a bit lower at B = N^(1-κ). Low smoothing takes
care of the tail of the increment, since it gives back the requisite
power of N. For basepoint truncation use the classical second difference
bound. For the principal term (both truncated), C estimates through a
very high order beat the band target since B/N gains an inverse power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Smoothing

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Band test in uniformly local Sobolev gauges

For use in the smoothing argument. The hard band weight includes
a tiny background floor to accommodate gauges with positive weights
(and to control constant mode at the lowest scale).
The band estimate from a translation test is adapted here to moments
localized by the `spot` windows.
-/

section
open Filter Set MeasureTheory Gauge Ultra Cyl Micro
open scoped FastInstances
open Real

variable {M : ℕ} {N : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bandWt (M : ℕ) (N : ℝ) : Wt (Λ 4) where
  val k := if brk (freq k) ∈ Icc N (2 * N) then 1 else (max 1 N) ^ (-(M : ℝ))
  pos' _ := by split <;> positivity

abbrev band (M : ℕ) (N : ℝ) : Gauge (V 4 → E) :=
  loc (bandWt M N)

theorem band_shift {s : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ s) (hm : s ≤ M) (k : Λ 4) :
    bandWt M N k ≤ N ^ (-s) * sob s k := by
  have hp : 0 < N := one_pos.trans_le hn
  simp only [bandWt, max_eq_right hn, sob_apply]
  split
  · rename_i h
    rw [rpow_neg hp.le, le_inv_mul_iff₀ (rpow_pos_of_pos hp _), mul_one]
    exact rpow_le_rpow hp.le h.1 hs
  · exact (rpow_le_rpow_of_exponent_le hn (neg_le_neg hm)).trans
      (le_mul_of_one_le_right (rpow_nonneg hp.le _) (one_le_rpow (one_le_brk _) hs))

theorem band_high {f : Hy (V 4 → E)} {r N : Hy ℝ} {s : ℝ} (hn : Ev (1 ≤ N))
    (hs : 0 ≤ s) (hm : s ≤ M) (hf : f ≲g[loc (sob s)] r) :
    f ≲g[band M N] N ^ (-s) * r := by
  refine hf.map_mul_factor (.refl _) ?_
  filter_upwards [hn] with i hn
  intro b hb
  exact loc_ball.mpr ((loc_ball.mp hb).wmono_mul
    (rpow_nonneg (zero_le_one.trans hn) _) (band_shift hn hs hm))

theorem band_cd0 {f : Hy (V 4 → E)} {r N : Hy ℝ} (hn : Ev (1 ≤ N))
    (hf : f ≲g[cdGauge 0] r) : f ≲g[band M N] r := by
  simpa using band_high (M := M) hn (by norm_num) (by simp) hf.cd_loc

/-! ## Summation -/

private def ratio (s t : ℝ) := (2 : ℝ) ^ (2 * (s - t))
private def loss (s t : ℝ) := (2 : ℝ) ^ s / √(1 - ratio s t)

private theorem sum_ray {s t r : ℝ} (hs : 0 ≤ s) (ht : s < t) {a : Arr (Λ 4)}
    (h : ∀ N : ℝ, 1 ≤ N → Ball (bandWt M N) a (N ^ (-t) * r)) :
    Ball (sob s) a (loss s t * r) := by
  have hr : 0 ≤ r := by simpa using (h 1 le_rfl).nonneg
  have hn : 2 * (s - t) < 0 := by linarith only [ht]
  have hp : 0 < ratio s t := rpow_pos_of_pos (by norm_num) _
  have hq : ratio s t < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) hn
  refine ⟨by unfold loss; positivity, fun S => ?_⟩
  let v (k : Λ 4) := brk (freq k) ^ (2 * (s - t))
  have e : (loss s t * r) ^ 2 = ((2 : ℝ) ^ s * r) ^ 2 / (1 - ratio s t) * 1 := by
    rw [loss, div_mul_eq_mul_div, div_pow, sq_sqrt (sub_nonneg.mpr hq.le), mul_one]
  rw [e]
  refine sum_le_of_shell hp.le hq (sq_nonneg _) (v := v)
    (fun _ => rpow_pos_of_pos (brk_pos _) _) ?_ S zero_le_one
    (fun _ _ => rpow_le_one_of_one_le_of_nonpos (one_le_brk _) hn.le)
  intro k S hv
  let N := brk (freq k)
  have hN : 0 < N := brk_pos _
  have hlo (j) (hj : j ∈ S) : brk (freq j) ∈ Icc N (2 * N) := by
    constructor
    · by_contra! hl
      exact not_lt_of_ge (hv j hj).2 (rpow_lt_rpow_of_neg (brk_pos _) hl hn)
    · by_contra! hl
      have hh := rpow_le_rpow_of_nonpos (by positivity) hl.le hn.le
      rw [mul_rpow (by norm_num) hN.le] at hh
      exact not_lt_of_ge hh (hv j hj).1
  calc
    _ ≤ ((2 * N) ^ s) ^ 2 * ∑ j ∈ S, (bandWt M N j * ‖a j‖) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      rw [← mul_pow, sob_apply]
      simp only [bandWt, ite_eq_left (hlo j hj), one_mul]
      have hj0 := brk_pos (freq j)
      gcongr
      exact (hlo j hj).2
    _ ≤ ((2 * N) ^ s) ^ 2 * (N ^ (-t) * r) ^ 2 :=
      mul_le_mul_of_nonneg_left ((h N (one_le_brk _)).bound _) (sq_nonneg _)
    _ = ((2 : ℝ) ^ s * r) ^ 2 * v k := by
      change _ = _ * N ^ (2 * (s - t))
      rw [mul_rpow (by norm_num) hN.le, two_mul, rpow_add hN,
        sub_eq_add_neg, rpow_add hN]
      ring

theorem assemble {s t : ℝ} {f : Hy (V 4 → E)} {r : Hy ℝ} (hs : 0 ≤ s) (ht : s < t)
    (h : ∀ N : Hy ℝ, Ev (1 ≤ N) → f ≲g[band M N] N ^ (-t) * r) :
    f ≲g[loc (sob s)] r := by
  obtain ⟨C, hc, _, he⟩ := gbound_uniform (fun N => 1 ≤ N) (band M) (fun _ => f)
    (fun N => N ^ (-t) * r) (.of_forall fun _ _ => loc_valid _) h
  refine ⟨loss s t * (C * |r|), ?_, ?_⟩
  · filter_upwards [he] with i hi
    refine loc_ball.mpr ⟨(loc_ball.mp (hi 1 le_rfl)).at_zero, fun j => ?_⟩
    have hu := (loc_ball.mp (hi 1 le_rfl)).bound j
    refine TorBall.of_test hu.per hu.continuous fun L hL => sum_ray (M := M) hs ht fun N hn => ?_
    have ha := ((loc_ball.mp (hi N hn)).bound j).test hL
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (zero_le_one.trans hn) _), mul_left_comm] at ha
    exact ha
  · rw [Budget.bound_base] at hc ⊢
    have ha : |r| ≲ r := ⟨1, one_pos, .of_forall (by simp)⟩
    exact Bound.const_mul _ (by simpa only [one_mul] using hc.mul ha)

/-! ## Translation test -/

def step (N : ℝ) (i : Fin 4) : V 4 := Pi.single i (N⁻¹ / 8)

theorem step_le (hn : 1 ≤ N) (i : Fin 4) : ‖step N i‖ ≤ N⁻¹ / 8 := by
  have hn' : 0 < N := one_pos.trans_le hn
  simp [step, Pi.norm_single, abs_of_pos hn']

private theorem phase {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ 2 * ‖cis x - 1‖ := by
  let y := Complex.I * (x : ℂ)
  have hy : ‖y‖ = |x| := by simp [y]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := y) (by rw [hy]; linarith only [hx])
  have e := norm_sub_rev (y.exp - 1) y
  have b := norm_le_norm_sub_add y (y.exp - 1)
  rw [cis]
  change _ ≤ 2 * ‖y.exp - 1‖
  rw [hy] at b h
  linarith only [h, e, b, hy, mul_le_mul_of_nonneg_right hx (abs_nonneg x)]

private theorem phase_weight (hn : 1 ≤ N) (hm : 1 ≤ M) (k : Λ 4) :
    bandWt M N k ≤ N⁻¹ + 64 * ∑ i, ‖osc k (step N i) - 1‖ := by
  have hp : 0 < N := one_pos.trans_le hn
  simp only [bandWt, max_eq_right hn]
  split
  case isFalse =>
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn (neg_le_neg (by exact_mod_cast hm))
  rename_i hk
  let S := ∑ i, ‖osc k (step N i) - 1‖
  have hs : 0 ≤ S := by unfold S; positivity
  have hb : ‖freq k‖ ≤ 16 * N * S := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hu : |freq k i| ≤ 2 * N := (abs_le_brk _ i).trans hk.2
    have hv : |freq k i| / N ≤ 2 := (div_le_iff₀ hp).mpr hu
    have e : osc k (step N i) = cis (freq k i / N / 8) := by
      rw [osc, step, dotProduct_single]; congr 1; ring
    have hm : |freq k i / N / 8| ≤ 1 / 2 := by
      rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith only [hv]
    have hb : ‖osc k (step N i) - 1‖ ≤ S :=
      Finset.single_le_sum (f := fun i => ‖osc k (step N i) - 1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have ha := phase hm
    rw [← e, abs_div, abs_div, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ha
    rw [Real.norm_eq_abs, mul_right_comm, ← div_le_iff₀ hp]
    linarith only [ha, hb]
  have h := hk.1.trans (brk_le _)
  norm_num at h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_inv_cancel₀ hp.ne']
  change _ ≤ 1 + N * (64 * S)
  linarith only [h, hb]

/-- Parseval, centered cell. -/
theorem via_cell {f : V 4 → ℂ} (hp : TPer f) (hc : Continuous f) {r : ℝ}
    (h : L2 (volume.restrict (Metric.closedBall 0 (1 / 2))) f r) :
    Ball 1 (analyze f) r := by
  refine (ball_analyze_iff (memLp_tvol hc _)).mpr ⟨h.lnonneg, ?_⟩
  rw [← (hp.map (fun z => ‖z‖ ^ 2)).integral_closedBall 0]
  exact h.lintegral_sq

def jump (h : V 4) (f : V 4 → ℂ) (x : V 4) := f (x + h) - f x

private theorem phase_ray (hn : 1 ≤ N) (hm : 1 ≤ M) {r s : ℝ}
    {f u : V 4 → ℂ} (hp : TPer f) (hc : Continuous f)
    (he : ∀ x, ‖x‖ < 3 / 4 → f x = u x)
    (hr : L2 volume u r) (hs : ∀ i, L2 volume (jump (step N i) u) s) :
    Ball (bandWt M N) (analyze f) (N⁻¹ * r + 64 * (4 * s)) := by
  have hz : 0 < N := one_pos.trans_le hn
  let a := analyze f
  have hcub (x : V 4) (hx : x ∈ Metric.closedBall 0 (1 / 2)) : ‖x‖ ≤ 1 / 2 := by simpa using hx
  have hf : Ball 1 a r := by
    refine via_cell hp hc (hr.lrestrict.lcongr ?_)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (he x ((hcub x hx).trans_lt (by norm_num))).symm
  let w i k := ‖osc k (step N i) - 1‖
  have hb (i : Fin 4) : Ball 1 (fun k => w i k • a k) s := by
    let h := step N i
    have hj : Ball 1 (analyze ((fun x => f (x + h)) - f)) s := by
      refine via_cell ((hp.comp_add h).sub hp) ((hc.comp (continuous_id.add continuous_const)).sub hc)
        ((hs i).lrestrict.lcongr ?_)
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      change u (x + h) - u x = f (x + h) - f x
      rw [he, he]
      · linarith only [hcub x hx]
      · have hu : ‖h‖ ≤ N⁻¹ / 8 := step_le hn i
        linarith only [hcub x hx, hu, norm_add_le x h, inv_le_one_of_one_le₀ hn]
    refine hj.dom (fun k => ?_)
    rw [map_sub, Pi.sub_apply, hp.analyze_comp_add (integrable_tvol hc), ← sub_one_mul,
      norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w i k from norm_nonneg _)]
  have hsum := Ball.sum (t := Finset.univ) (fun i _ => hb i)
  have h := (hf.rsmul N⁻¹).add (hsum.rsmul 64)
  rw [abs_of_pos (inv_pos.mpr hz), abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h
  norm_num only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  refine h.dom fun k => ?_
  rw [Wt.one_apply, one_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply,
    ← Finset.sum_smul, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((phase_weight hn hm k).trans (le_abs_self _)) (norm_nonneg _)

def window (f : V 4 → E) (j : ℤ) (L : E →L[ℝ] ℝ) (x : V 4) : ℂ :=
  L (spotIn x • f (dy j x))

theorem via_jump {f : Hy (V 4 → E)} {r N : Hy ℝ} (hn : Ev (1 ≤ N)) (hm : 1 ≤ M)
    (hc : Ev (IsCd 0 f))
    (h : ∀ (j : Hy ℤ) (L : Hy (E →L[ℝ] ℝ)), Ev (‖L‖ ≤ 1) →
      (window f j L ≲g[L2 volume] r) ∧
      ∀ t : Hy (V 4), Ev (‖t‖ ≤ N⁻¹) →
        jump t (window f j L) ≲g[L2 volume] N ^ (-(1 / 20 : ℝ)) * r) :
    f ≲g[band M N] N ^ (-(1 / 20 : ℝ)) * r := by
  refine GBound.loc_of_spot (hc.mono fun h => h.at_zero) fun j => ?_
  obtain ⟨b, hb, _, hu⟩ := L_ev.uniform_const (fun L => ‖L‖ ≤ 1) (window f j) r (fun L hL => (h j L hL).1)
  obtain ⟨d, hd, _, hv⟩ := L_ev.uniform_const
    (fun p : (E →L[ℝ] ℝ) × V 4 => ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ N⁻¹)
    (fun p => jump p.2 (window f j p.1)) _
    (fun p hp => (h j p.1 (hp.mono fun h => h.1)).2 p.2 (hp.mono fun h => h.2))
  refine ⟨N⁻¹ * b + 64 * (4 * d), ?_, ?_⟩
  · filter_upwards [hu, hv, hc, hn] with i hu hv hc hn
    have hp := tPer_spot j f
    have hd := (hc.contDiff_spot (by simp) j).continuous
    refine TorBall.of_test hp hd fun L hL => phase_ray hn hm
      (hp.map fun x => (L x : ℂ))
      (Complex.continuous_ofReal.comp (L.continuous.comp hd))
      ?_ (hu L hL) ?_
    · intro x hx
      have he := (mask_spotIn.short.smul_left (fun y => f (dy j y))).wrap_eq hx
      rw [spot, look_def]
      exact congrArg (fun x => (L x : ℂ)) he
    · intro k
      exact hv (L, step N k) ⟨hL, (step_le hn k).trans
        (by have : 0 ≤ N⁻¹ := inv_nonneg.mpr (zero_le_one.trans hn); linarith only [this])⟩
  · have e : N⁻¹ ≲ N ^ (-(1 / 20 : ℝ)) := by
      apply Bound.of_abs_le
      filter_upwards [hn] with i hn
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hn)), ← rpow_neg_one]
      exact (rpow_le_rpow_of_exponent_le hn (by norm_num : (-1 : ℝ) ≤ -(1 / 20))).trans (le_abs_self _)
    rw [Budget.bound_base] at hb hd ⊢
    exact (e.mul hb).add ((hd.const_mul _).const_mul _)

end

/-! ## Interpolation -/

open scoped VacuumCollapse.Extensions.Matrix
open Filter Set MeasureTheory Gauge Ultra Cyl Damping
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Micro

/-- The input from velocity averaging. -/
def Gain : Prop :=
  ∀ {d d' : Hy Seed} {r N : Hy ℝ} {M : ℕ},
    Gate 1 0 d → Gate 1 0 d' →
    d'.1 - d.1 ≲g[hLoc 1] r → d'.2 - d.2 ≲g[phaseGauge 1 0] r →
    Ev (1 ≤ N) → 1 ≤ M →
    stressSeed d' - stressSeed d ≲g[band M N] N ^ (-(1 / 20 : ℝ)) * r

/-! ## Truncation -/

private def smooth (B : ℝ) (e : Seed) : Seed :=
  (trimLoc B e.1, unpack 1 (trimLoc B (pack e.2)))

variable {s : ℝ} {B r : Hy ℝ} {e : Hy Seed} {i j : ℕ} {y : Hy (Phase 3)}

section
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b]
include rel

private theorem slots :
    GBound R (srcH s) e r ↔
    GBound R (hLoc (s + 1)) e.1 r ∧ GBound R (phaseGauge 1 (⌈s⌉₊ + 15)) e.2 r :=
  (loc_evValid _).prod_iff phaseGauge_valid.evValid

private theorem slots_plus :
    GBound R (srcHPlus s) e r ↔
    GBound R (hLoc (s + 21)) e.1 r ∧ GBound R (phaseGauge 1 (⌈s⌉₊ + 15)) e.2 r :=
  (loc_evValid _).prod_iff phaseGauge_valid.evValid

private theorem pack_h (h : GBound R (phaseGauge 1 i) y r) :
    GBound R (loc (sob i)) (pack y) r := by
  obtain ⟨C, _, hc⟩ := pack_bound 3 i 1 (by decide)
  exact (h.map_const_factor C (.of_forall (fun _ hy => hc hy))).cd_loc

private theorem unpack_h {z : Hy (V (3 + 3) → ℝ)}
    (h : GBound R (loc (sob ((i : ℝ) + 4))) z r) :
    GBound R (phaseGauge 1 i) (unpack 1 z) r := by
  obtain ⟨C, _, hc⟩ := unpack_bound 3 i 1 (by decide)
  exact (h.loc_cd (k := i) (by linarith)).map_const_factor C (.of_forall (fun _ hy => hc hy))

variable [DilationAPI]

private theorem smooth_bound (hB : Ev (0 < B)) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : GBound R (hLoc ((i : ℝ) + 4 - δ)) e.1 r) (hg : GBound R (phaseGauge 1 j) e.2 r)
    (hj : (i : ℝ) + 4 - δ ≤ j) :
    GBound R (srcG 1 i) (smooth B e) (B ^ δ * r) := by
  let t := (i : ℝ) + 4
  rw [show δ = t - (t - δ) by ring]
  have ht : t - δ ≤ t := sub_le_self _ hd
  exact src_iff.mpr ⟨(hf.loc_trim hB ht).loc_cd (by unfold t; linarith),
    unpack_h (((pack_h hg).loc_of_le hj).loc_trim hB ht)⟩

end

section
variable [DilationAPI]

private theorem smooth_tame (hB : Ev (0 < B))
    (h : e ≲g[srcG 1 12] 1) (i : ℕ) :
    smooth B e ≲g[srcG 1 i] B ^ (i - 2) := by
  have hu : (i : ℝ) + 4-↑(i - 2 : ℕ) ≤ (12 : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast show i + 4 ≤ 12 + (i - 2) by omega
  simpa using smooth_bound hB (by positivity) ((src_fst h).cd_loc.loc_of_le hu) (src_snd h) hu

private theorem smooth_small (hB : Ev (0 < B)) (h : e ≺₀g[srcG 1 12] 1) :
    smooth B e ≺₀g[srcG 1 8] 1 := by
  have hu : ((8 : ℕ) : ℝ) + 4 - 0 ≤ (12 : ℕ) := by norm_num
  simpa using smooth_bound hB le_rfl ((src_fst h).cd_loc.loc_of_le hu) (src_snd h) hu

private theorem smooth_diff (hs : 0 ≤ s) (hB : Ev (0 < B))
    (h : e ≲g[srcH s] r) (i : ℕ) :
    smooth B e ≲g[srcG 1 i] B ^ ((i : ℝ) + 3) * r := by
  obtain ⟨hf, hg⟩ := slots.mp h
  exact smooth_bound hB (by positivity) (hf.loc_of_le (by linarith only [hs])) hg
    (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈s⌉₊])

private theorem tail_phase (hB : Ev (0 < B)) (hg : e.2 ≲g[phaseGauge 1 j] r)
    {s : ℝ} (hs : 0 ≤ s) (hj : (i : ℝ) + 4 + s ≤ j) :
    e.2 - (smooth B e).2 ≲g[phaseGauge 1 i] B ^ (-s) * r := by
  rw [show -s = ((i : ℝ) + 4) - ((i : ℝ) + 4 + s) by ring]
  refine (unpack_h (((pack_h hg).loc_of_le hj).loc_sub_trim hB (le_add_of_nonneg_right hs))).congr ?_
  filter_upwards [hg.mem] with i hi
  rcases hi with ⟨_, hb⟩
  have hv := hb.1
  rw [map_sub, unpack_pack hv.at_zero hv.profile]
  rfl

private theorem tail_base {d : Hy Seed} (hd : SobGate s d) (hB : Ev (0 < B)) :
    d - smooth B d ≲g[srcG 1 3] B ^ (-(s + 8)) := by
  let t := ((3 : ℕ) : ℝ) + 4
  have hs : 0 ≤ s + 8 := by linarith only [hd.nonneg]
  have hj : t + (s + 8) ≤ (⌈s⌉₊ + 15 : ℕ) := by unfold t; push_cast; linarith only [Nat.le_ceil s]
  have h := (((src_fst hd.src).cd_loc.loc_of_le hj).loc_sub_trim hB (le_add_of_nonneg_right hs)).loc_cd
    (k := 3) (by norm_num [t])
  rw [show t - (t + (s + 8)) = -(s + 8) by ring] at h
  have hu : d - smooth B d ≲g[srcG 1 3] B ^ (-(s + 8)) * 1 :=
    src_iff.mpr ⟨h, tail_phase hB (src_snd hd.src) hs hj⟩
  simpa using hu

private theorem tail_diff (hs : 0 ≤ s) (hB : Ev (0 < B)) (h : e ≲g[srcH s] r) :
    (e.1 - (smooth B e).1 ≲g[hLoc 1] B ^ (-s) * r) ∧
    (e.2 - (smooth B e).2 ≲g[phaseGauge 1 0] B ^ (-s) * r) := by
  obtain ⟨hf, hg⟩ := slots.mp h
  refine ⟨?_, tail_phase hB hg hs (by push_cast; linarith only [Nat.le_ceil s])⟩
  rw [show -s = 1 - (s + 1) by ring]
  exact hf.loc_sub_trim hB (by linarith only [hs])

end

/-! ## Exponents -/

variable {M : ℕ} {b : ℝ}

private structure Exponents (s : ℝ) (M : ℕ) (b : ℝ) : Prop where
  min : 1 ≤ M
  budget : M + 8 ≤ gasBudget ⌈s⌉₊
  pos : 0 < b
  tail : -(1 / 20) + b * (-s) ≤ -(s + 1 / 100)
  cross : b * (-(s + 8) + 6) ≤ -(s + 1 / 100)
  main : -(M : ℝ) + b * (M + 6) ≤ -(s + 1 / 100)

private theorem exponents (hs : 0 ≤ s) : ∃ M b, Exponents s M b := by
  let x := (⌈s⌉₊ : ℝ) + 100
  have hx : s + 100 ≤ x := add_le_add_left (Nat.le_ceil s) _
  have hp : 1 < 100 * x := by linarith only [hx, hs]
  let κ := (100 * x)⁻¹
  have hk : 0 < κ := inv_pos.mpr (one_pos.trans hp)
  have he : κ * (100 * x) = 1 := inv_mul_cancel₀ (one_pos.trans hp).ne'
  have h := mul_le_mul_of_nonneg_left hx hk.le
  refine ⟨100 * (⌈s⌉₊ + 100) ^ 2, 1 - κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (by positivity)
  · rw [gasBudget_eq]
    have h1 : (⌈s⌉₊ + 100) ^ 2 ≤ (⌈s⌉₊ + 100) ^ 3 := by gcongr; omega
    have h2 : 0 < (⌈s⌉₊ + 100) ^ 2 := by positivity
    omega
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  · linarith only [he, hk, h]
  · linarith only [he, hk, h]
  · push_cast
    change -(100 * x ^ 2) + (1 - κ) * (100 * x ^ 2 + 6) ≤ _
    linarith only [congrArg (· * x) he, hk, hx]

/-! ## Band estimate -/

variable {N : Hy ℝ}

private theorem powers (hn : Ev (1 ≤ N)) {x y z : ℝ} (h : x + b * y ≤ z) :
    N ^ x * (N ^ b) ^ y ≲ N ^ z := by
  apply Bound.of_abs_le
  filter_upwards [hn] with i hn
  have hp := one_pos.trans_le hn
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact (Real.rpow_le_rpow_of_exponent_le hn h).trans (le_abs_self _)

private def sec (d e : Seed) := stressSeed (d + e) - stressSeed d

variable [DilationAPI] [StabilityAPI] {d : Hy Seed}

private theorem sec_smooth (hd : SobGate s d) (he : e ≺₀g[srcG 1 12] 1)
    (hr : e ≲g[srcH s] r) (p : Exponents s M b) (hn : Ev (1 ≤ N))
    (ht : (N ^ b) ^ (-(s + 8)) ≺ 1) :
    sec d (smooth (N ^ b) e) ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
  let B : Hy ℝ := N ^ b
  let f : Hy Seed := smooth B d
  let g : Hy Seed := smooth B e
  have hB : Ev (1 ≤ B) := hn.mono (fun h => Real.one_le_rpow h p.pos.le)
  have hb := hB.mono (fun h => one_pos.trans_le h)
  have hd0 : Gate 1 0 d := hd.gate (by omega)
  have hd12 := lower_src hd.src (i := 12) (by omega)
  have hg := smooth_small hb he
  have ht0 := tail_base hd hb
  have ht1 : f - d ≺₀g[srcG 1 3] 1 :=
    ((srcG_valid.evValid.neg ht0).congr (.of_forall (neg_sub ..))).trans_rel
      (Budget.little_base.mpr ht.little)
  have hm : Modeled (Gentle (M + 8)) f.1 :=
    modeled_of_close (lower_modeled hd.modeled p.budget)
      (src_fst (lower_src ht1 (by decide)))
  have hm' : Modeled (Gentle (M + 8)) (f + g).1 := by
    have h' : (f + g) - f ≺₀g[srcG 1 8] 1 :=
      hg.congr (.of_forall (add_sub_cancel_left ..).symm)
    exact modeled_of_close hm (src_fst (lower_src h' (by decide)))
  have hf0 : Gate 1 0 f := by
    have hu : ((8 : ℕ) : ℝ) + 4 - 0 ≤ (12 : ℕ) := by norm_num
    exact .of_higher (.inl rfl) hm
      (by simpa using smooth_bound hb le_rfl ((src_fst hd12).cd_loc.loc_of_le hu) (src_snd hd12) hu)
      (by omega) (le_refl 8)
  -- Change the basepoint, paying for both differences.
  have hdiff : sec d g - sec f g ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
    have hdif : g ≲g[srcG 1 3] B ^ (6 : ℝ) * r := by
      rw [show (6 : ℝ) = ↑(3 : ℕ) + 3 by norm_num]
      exact smooth_diff hd.nonneg hb hr 3
    have hx := out_snd (hf0.cross hd0 (hf0.add_small hg) (hd0.add_small hg) ht0 hdif)
    have hc : B ^ (-(s + 8)) * B ^ (6 : ℝ) ≲ N ^ (-(s + 1 / 100)) := by
      have ha := powers hn (b := b) (x := 0) (y := -(s + 8) + 6) (z := -(s + 1 / 100)) (by simpa using p.cross)
      simp only [Real.rpow_zero, one_mul] at ha
      exact (Bound.of_ev_eq (hb.mono (fun h => (Real.rpow_add h _ _).symm))).trans ha
    refine (band_cd0 hn hx).trans_base ?_
    simpa only [mul_assoc] using hc.mul (Bound.refl r)
  -- Through the high order.
  have hu (i : ℕ) : f + g ≲g[srcG 1 i] B ^ (i - 2) :=
    srcG_valid.evValid.add (smooth_tame hb hd12 i) (smooth_tame hb he.bound i)
  have hv (i : ℕ) : (f + g) - f ≲g[srcG 1 i] (B ^ 3 * r) * B ^ i := by
    refine ((smooth_diff hd.nonneg hb hr i).congr (.of_forall (add_sub_cancel_left ..).symm)).trans_base
      (Bound.of_ev_eq ?_)
    filter_upwards [hb] with k h
    rw [Real.rpow_add h, Real.rpow_natCast]
    norm_num; ring
  have hx := out_snd (StabilityAPI.tame (.inl rfl) hB hm hm'
    (fun i _ => smooth_tame hb hd12 i) (fun i _ => hu i) (fun i _ => hv i))
  have hmain : sec f g ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
    refine (band_high hn (by positivity) le_rfl hx.cd_loc).trans_base ?_
    refine (Bound.of_ev_eq ?_).trans ((powers hn p.main).mul (Bound.refl r))
    filter_upwards [hb] with i h
    change _ = N ^ (-(M : ℝ)) * B ^ ((M : ℝ) + 6) * r
    rw [Real.rpow_add h, Real.rpow_natCast, pow_add]
    norm_num; ring
  exact ((loc_evValid _).add hdiff hmain).congr (.of_forall (sub_add_cancel ..))

private theorem sec_band (gain : Gain) (hd : SobGate s d) (he : e ≺₀g[srcG 1 12] 1)
    (hr : e ≲g[srcH s] r) (p : Exponents s M b) (hn : Ev (1 ≤ N)) :
    sec d e ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
  have hd0 : Gate 1 0 d := hd.gate (by omega)
  have hd' := hd0.add_small (lower_src he (by decide))
  let B : Hy ℝ := N ^ b
  by_cases h : 1 ≲ B ^ (-(s + 8))
  · -- Here gain alone pays.
    have ha : 1 ≲ B ^ (-s) := by
      refine h.trans (Bound.of_abs_le ?_)
      filter_upwards [hn] with i hi
      have hb : 1 ≤ B := Real.one_le_rpow hi p.pos.le
      rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hb) _)]
      exact (Real.rpow_le_rpow_of_exponent_le hb (by linarith only)).trans (le_abs_self _)
    obtain ⟨hf, hg⟩ := slots.mp (hr.congr (y := (d + e) - d)
      (.of_forall (add_sub_cancel_left ..).symm))
    have hp : (d + e).2 - d.2 ≲g[phaseGauge 1 0] r :=
      hg.map (.of_forall fun _ h => PhaseBall.of_le h (Nat.zero_le _))
    refine (gain hd0 hd' (hf.loc_of_le (by linarith only [hd.nonneg])) hp hn p.min).trans_base ?_
    have ht := ((Bound.refl (N ^ (-(1 / 20 : ℝ)))).mul ha).trans (powers hn p.tail)
    simpa only [mul_one] using ht.mul (Bound.refl r)
  have hb : Ev (0 < B) := hn.mono fun h => Real.rpow_pos_of_pos (one_pos.trans_le h) _
  let g : Hy Seed := smooth B e
  have hg := hd0.add_small (smooth_small hb he)
  obtain ⟨hf, hu⟩ := tail_diff hd.nonneg hb hr
  have hv := gain hg hd'
    (hf.congr (.of_forall (add_sub_add_left_eq_sub _ _ _).symm))
    (hu.congr (.of_forall (add_sub_add_left_eq_sub _ _ _).symm)) hn p.min
  have ha : sec d e - sec d g ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
    refine (hv.congr (.of_forall (sub_sub_sub_cancel_right ..).symm)).trans_base ?_
    simpa only [mul_assoc] using (powers hn p.tail).mul (Bound.refl r)
  exact ((loc_evValid _).add ha (sec_smooth hd he hr p hn h)).congr
    (.of_forall (sub_add_cancel ..))

/-! ## Linear estimates and errors -/

omit [DilationAPI] [StabilityAPI] in
private theorem tiny_scale (w : Hy ℝ) {u : Hy ℝ} (hu : Ev (u ≠ 0)) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t * w ≺₀[Budget.base] 1 ∧ (t * w) ^ 2 ≲ t * u := by
  obtain ⟨ε, hε, hp⟩ := Budget.exists_eps .base
  have he : Ev (∃ t : ℝ, 0 < t ∧ |t * w| ≤ ε ∧ (t * w) ^ 2 ≤ |t * u|) := by
    filter_upwards [hp, hu] with i hp hu
    let t := min (ε / (|w| + 1)) (|u| / (w ^ 2 + 1))
    have ht : 0 < t := by unfold t; positivity
    refine ⟨t, ht, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos ht]
      exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le)
        ((le_div_iff₀ (by positivity)).mp (min_le_left ..))
    · rw [abs_mul, abs_of_pos ht, mul_pow, sq t, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le)
        ((le_div_iff₀ (by positivity)).mp (min_le_right ..))
  obtain ⟨t, ht⟩ := ev_exists.mp he
  have ha : t * w ≲ ε := Bound.of_abs_le (ht.mono fun h => h.2.1.trans (le_abs_self _))
  exact ⟨t, ht.mono fun h => h.1, Budget.little_base.mpr
    (ha.trans_little (Budget.little_base.mp hε.little)), Bound.of_abs_le
      (ht.mono fun h => by rw [abs_of_nonneg (sq_nonneg _)]; exact h.2.2)⟩

private theorem linear_band (gain : Gain) (hd : SobGate s d) (he : Ev ((srcG 1 12).mem e))
    (hr : e ≲g[srcH s] r) (p : Exponents s M b) (hn : Ev (1 ≤ N)) :
    dStressSeed d e ≲g[band M N] N ^ (-(s + 1 / 100)) * r := by
  obtain ⟨w, hw⟩ := ev_exists.mp he
  have hew := GBound.of_ball (b := Budget.base) hw
  have hd0 : Gate 1 0 d := hd.gate (by omega)
  have law : Ev (∀ t : ℝ, dStressSeed d (t • e) = t • dStressSeed d e) := by
    filter_upwards [hd0.law, (lower_src hew (i := 8) (by decide)).mem] with i hi h8
    intro t
    exact congrArg Prod.snd (hi.smul h8 t)
  have hsrc := (srcH_valid (s := s) (loc_valid _)).evValid
  by_cases h : Ev (r = 0)
  · have hz := hsrc.zero_iff.mp (hr.trans_base (Bound.of_ev_eq h))
    refine (loc_evValid _).zero.congr ?_
    filter_upwards [hz, law] with i hi hlin
    have hh : e = 0 := Prod.ext (loc_separated _ hi.1) (phaseGauge_separated hi.2)
    rw [hh] at hlin ⊢
    simpa only [smul_zero, zero_smul] using (hlin 0).symm
  have hu : Ev (N ^ (-(s + 1 / 100)) * r ≠ 0) := by
    filter_upwards [hn, ev_not.mpr h] with i hn hr
    exact mul_ne_zero (Real.rpow_pos_of_pos (one_pos.trans_le hn) _).ne' hr
  obtain ⟨t, hp, ht, ht2⟩ := tiny_scale w hu
  have hw' := srcG_valid.evValid.smul (Budget.Bound.refl t) hew
  have hl := hw'.trans_rel ht
  have hdt := hd0.add_small (lower_src hl (by decide))
  have hs := sec_band gain hd hl (hsrc.smul (Budget.Bound.refl t) hr) p hn
  have hs := hs.trans_base (Bound.of_ev_eq (.of_forall (mul_left_comm _ _ _)))
  have hq := (band_cd0 (M := M) hn
    (out_snd (hd0.quad_add hdt (lower_src hw' (by decide))))).trans_base ht2
  have hx : t • dStressSeed d e ≲g[band M N] t * (N ^ (-(s + 1 / 100)) * r) := by
    refine ((loc_evValid _).sub hs hq).congr (law.mono fun hi => ?_)
    rw [← hi]; exact sub_sub_cancel _ _
  refine (((loc_evValid _).smul (Budget.Bound.refl t⁻¹) hx).trans_base
    (Bound.of_ev_eq (hp.mono fun h => inv_mul_cancel_left₀ h.ne' _))).congr ?_
  exact hp.mono fun h => inv_smul_smul₀ h.ne' _

variable (gain : Gain)
include gain

private theorem linear_est (hd : SobGate s d) (he : Ev ((srcG 1 12).mem e))
    (hr : e ≲g[srcH s] r) :
    dStressSeed d e ≲g[hLoc (s + 1 / 1000)] r := by
  obtain ⟨_, _, p⟩ := exponents hd.nonneg
  exact assemble (by linarith only [hd.nonneg]) (by linarith only) (fun _ => linear_band gain hd he hr p)

private theorem sec_est (hd : SobGate s d) (he : e ≺₀g[srcG 1 12] 1) (hr : e ≲g[srcH s] r) :
    sec d e ≲g[hLoc (s + 1 / 1000)] r := by
  obtain ⟨_, _, p⟩ := exponents hd.nonneg
  exact assemble (by linarith only [hd.nonneg]) (by linarith only) (fun _ => sec_band gain hd he hr p)

section
omit [DilationAPI] [StabilityAPI] gain

private theorem lower_h {R : Hy ℝ → Hy ℝ → Prop} [GRel R .base] (hs : 100 ≤ s)
    (he : GBound R (srcH s) e r) : GBound R (srcG 1 12) e r := by
  obtain ⟨hf, hg⟩ := slots.mp he
  exact src_iff.mpr ⟨hf.loc_cd (by norm_num; linarith only [hs]),
    hg.map (.of_forall (fun _ h => PhaseBall.of_le h (by omega)))⟩

private theorem lower_plus (hs : 100 ≤ s)
    (he : e ≺₀g[srcHPlus s] 1) :
    e ≺₀g[srcG 1 (⌈s⌉₊ + 15)] 1 := by
  obtain ⟨hf, hg⟩ := slots_plus.mp he
  exact src_iff.mpr ⟨hf.loc_cd (by
    push_cast; linarith only [Nat.ceil_lt_add_one (by linarith only [hs] : 0 ≤ s)]), hg⟩

private theorem interp (hs : 100 ≤ s) {x : Hy Tensor} (h : x ≺₀g[cdGauge 0] r)
    (h' : x ≲g[hLoc (s + 1 / 1000)] r) :
    x ≺₀g[hLoc s] r := by
  let t := s + 1 / 1000
  let θ := s / t
  have hp : 0 < t := by unfold t; linarith only [hs]
  have ht : θ ∈ Ioo 0 1 := ⟨div_pos (by linarith only [hs]) hp,
    (div_lt_one hp).mpr (by unfold t; linarith)⟩
  have he := h.cd_loc.loc_interp h' ht
  rw [Nat.cast_zero, mul_zero, zero_add, show θ * (s + 1 / 1000) = s from div_mul_cancel₀ s hp.ne'] at he
  refine he.trans_base (Bound.of_abs_le (.of_forall ?_))
  intro i
  rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr ht.2.le) ht.1.le, sub_add_cancel,
    Real.rpow_one, abs_abs]

end

private theorem mixed {d' : Hy Seed}
    (hs : 100 ≤ s) (hd : SobGate s d) (hd' : SobGate s d')
    (hx : d' - d ≺₀g[srcG 1 3] 1)
    (he : e ≺₀g[srcG 1 12] 1)
    (hr : e ≲g[srcH s] r) :
    sec d' e - dStressSeed d e ≺₀g[hLoc s] r := by
  refine interp hs ?_ ((loc_evValid _).sub
    (sec_est gain hd' he hr) (linear_est gain hd he.mem hr))
  have h : Gate 1 0 d := hd.gate (by omega)
  have h' : Gate 1 0 d' := hd'.gate (by omega)
  have he8 := lower_src he (i := 8) (by decide)
  have h3 := lower_src (lower_h hs hr) (i := 3) (by decide)
  have hc : sec d' e - sec d e ≺₀g[cdGauge 0] r := by
    obtain ⟨u, hu, ht⟩ := hx
    refine (out_snd (h.cross h' (h.add_small he8) (h'.add_small he8) (.of_ball hu) h3)).trans_rel ?_
    simpa only [one_mul] using GRel.mul_left ht (Budget.Bound.refl r)
  have hq : sec d e - dStressSeed d e ≺₀g[cdGauge 0] r := by
    have hv := (srcG_valid (ℓ := 1) (k := 3)).evValid
    refine (out_snd (h.quad_add (h.add_small he8) (hv.iff.mpr ⟨h3.mem, .refl _⟩))).trans_rel ?_
    simpa only [sq, one_mul] using GRel.mul_left
      (hv.norm (lower_src he (by decide))) (hv.norm h3)
  exact ((Cyl.cdGauge_evValid _).add hc hq).congr (.of_forall (sub_add_sub_cancel _ _ _))

theorem interpolate : SmoothingAPI where
  linear := linear_est gain
  secant := sec_est gain
  err_little hd hs he hr :=
    mixed gain hs hd hd (srcG_valid.evValid.zero.congr (.of_forall (sub_self _).symm)) (lower_h hs he) hr
  err_diff {s d x y r} hd hs hx hy hr := by
    have hxl := lower_plus hs hx
    have hyl := lower_plus hs hy
    have he := lower_src (srcG_valid.evValid.sub hxl hyl) (i := 12) (by omega)
    have hdy : d + y - d ≺₀g[srcG 1 (⌈s⌉₊ + 15)] 1 :=
      hyl.congr (.of_forall (add_sub_cancel_left ..).symm)
    refine (mixed gain hs hd (hd.of_close hdy) (lower_src hdy (by omega)) he hr).congr ?_
    filter_upwards [hd.low.law, (lower_src he (i := 8) (by decide)).mem,
      (lower_src hyl (i := 8) (by omega)).mem] with i hl hm hn
    have ha := hl.add hm hn
    rw [sub_add_cancel] at ha
    have ha' : dStressSeed d x = dStressSeed d (x - y) + dStressSeed d y := congrArg Prod.snd ha
    rw [sec, err, err, add_assoc, add_sub_cancel, ha']
    abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Smoothing
