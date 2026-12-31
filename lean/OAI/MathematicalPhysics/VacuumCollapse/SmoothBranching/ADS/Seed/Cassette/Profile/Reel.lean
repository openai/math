module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Console
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Playing the two-pulse rectangle

Assemble the scri data, including a possible additional early boost. The precursor
is a single odd (axial-type) mode; despite the parity symmetry it uses the equatorial
yaw direction. Its amplitude rises as a square. Through the two kicks we tune the
momentum to give a small but distinct axial signal in the gap. After the kicks we
leave only what should be a still smaller tail, with mass and angular controls as
in ADS (aseed), here following the two-pulse moment prescriptions of `Profile.Score`
and `Profile.Wave`.

Parameters: `U` (total time scale), `h = eps^(1/10)` small,
`θ` (0 by default, 1 when boosting the precursor), `τ` (boost time scale).
The tunings use `p : V 4`; we use the same parameter box for boosted data,
with only one coordinate active during the precursor.

Combine:

* `Reel` parameters, scri data and budgets
* `Console` cost estimates for scores
* `SeriesEngine`

A `Player` (machine working uniformly for this family) yields the Bondi pack,
correctness (`Canonical`), estimates both in the main and tight precursor
budgets (`Audio`), and comparison (causality, symmetry).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

/-! ## Tuning -/

def pole : V 3 := Pi.single 2 1

def swirl : V 3 →L[ℝ] Spin ℝ := LinearMap.toContinuousLinearMap {
  toFun w := ![![0, w 2, -w 1], ![-w 2, 0, w 0], ![w 1, -w 0, 0]]
  map_add' u v := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' t w := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp
}

lemma swirl_skew (w i j) : swirl w i j = -swirl w j i := by
  fin_cases i <;> fin_cases j <;> first|rfl|exact (neg_neg _).symm|exact neg_zero.symm

def setTune (x : ℝ × V 3) : Tune :=
  (1 / 2 - x.1 / 2, hook (swirl ((2 : ℝ) • x.2)))

lemma setTune_eventually : ∀ᶠ x in 𝓝 0, (setTune x).Fits := by
  have c : Continuous setTune := by
    have w : Continuous (fun x : ℝ × V 3 => swirl ((2 : ℝ) • x.2)) :=
      swirl.continuous.comp ((continuous_const (y := (2 : ℝ))).smul continuous_snd)
    refine (continuous_const.sub (continuous_fst.div_const _)).prodMk
      (continuous_pi fun i => continuous_pi fun j => ?_)
    unfold hook; split
    · exact (continuous_apply _).comp ((continuous_apply _).comp w)
    · exact continuous_const
  have e : setTune 0 = Tune.center := by
    simp only [setTune, Tune.center, Prod.fst_zero, Prod.snd_zero, smul_zero, map_zero,
      zero_div, sub_zero]
    congr 1
    funext i j; simp [hook]
  have t : Tendsto setTune (𝓝 0) (𝓝 Tune.center) := e ▸ c.continuousAt
  filter_upwards [t.eventually Tune.fits_near] with _ u
  apply u; intro i j
  simp only [setTune, hook, eq_comm (a := i.2)]
  split
  · exact swirl_skew ..
  · exact neg_zero.symm

lemma yaw_exists : ∃ J : ℝ, 0 < J ∧ ∀ m w, |m| ≤ 4 * J → ‖w‖ ≤ 4 * J →
    (setTune (m, w)).Fits := by
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp setTune_eventually
  refine ⟨d / 4, by positivity, fun m w hm hw => h ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact (max_le hm hw).trans (by rarith)

/-- Fixed size of gap kick (coefficient, actual angular mode multiplied by eps²). -/
def yaw := yaw_exists.choose

lemma yaw_pos : 0 < yaw := yaw_exists.choose_spec.1

/-- Keep knobs bounded globally. -/
def squash (p : V 4) : V 4 := fun i => p i * (atY (2 - (p i) ^ 2) ramp)

lemma squash_cd : ContDiff ℝ ∞ squash :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).mul (ramp.cd.comp
    (contDiff_const.sub ((contDiff_apply ℝ ℝ i).pow _)))

lemma squash_norm (p i) : |squash p i| ≤ 2 := by
  unfold squash
  rcases le_or_gt |p i| 2 with u|u
  · have r := ramp_range (2 - (p i) ^ 2)
    rw [abs_mul, abs_of_nonneg r.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) r.2).trans u
  have v : (2 : ℝ) ^ 2 ≤ (p i) ^ 2 := (pow_le_pow_left₀ (by norm_num) u.le 2).trans_eq (sq_abs _)
  rw [ramp_low (by rarith [v])]
  norm_num

lemma squash_eq {p} (hp : ‖p‖ ≤ 1) : squash p = p := by
  funext i
  have h : |p i| ≤ 1 := (norm_le_pi_norm p i).trans hp
  have v := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at v
  rw [squash, ramp_high (by rarith [v]), mul_one]

abbrev First := false
abbrev Last := true

def retune : Bool → ℝ × V 4 → ℝ × V 3
  | false, _ => (0, -yaw • pole)
  | true, (h, p) => (h ^ 21 * squash p 0, yaw • pole + h • sp (squash p))

lemma retune_cd (k) : ContDiff ℝ ∞ (retune k) := by
  have c := contDiff_pi.mp squash_cd
  cases k
  · exact contDiff_const
  · exact ((contDiff_fst.pow _).mul ((c 0).comp contDiff_snd)).prodMk
      (contDiff_const.add (contDiff_fst.smul
        (contDiff_pi.mpr fun i => (c i.succ).comp contDiff_snd)))

lemma retune_fits {h : ℝ} (hs : h ∈ Icc (0 : ℝ) 1) (hy : h ≤ yaw) (k p) :
    (setTune (retune k (h, p))).Fits := by
  have n : ‖sp (squash p)‖ ≤ 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => squash_norm p i.succ
  have y : ‖yaw • pole‖ = yaw := by
    simp [norm_smul, pole, Pi.norm_single, abs_of_pos yaw_pos]
  have fits (m : ℝ) (w) (u : |m| ≤ 4 * yaw) (v : ‖w‖ ≤ 4 * yaw) :=
    yaw_exists.choose_spec.2 m w u v
  cases k
  · apply fits
    · rw [abs_zero]; rarith [yaw_pos]
    · rw [neg_smul, norm_neg, y]; rarith [yaw_pos]
  apply fits
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1 21)]
    have e : h ^ 21 ≤ yaw := (pow_le_of_le_one hs.1 hs.2 (by decide)).trans hy
    exact (mul_le_mul e (squash_norm p 0) (abs_nonneg _) yaw_pos.le).trans (by rarith [yaw_pos])
  · refine (norm_add_le ..).trans ?_
    rw [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    rarith [mul_le_mul hy n (norm_nonneg _) yaw_pos.le, yaw_pos]

def drop (k : Bool) : Yarn (ℝ × V 4) := Yarn.of
  ((contDiff_const (c := (1 / 2 : ℝ))).sub ((retune_cd k).fst.div_const 2))

def spin (k : Bool) (a c : Fin 3) : Yarn (ℝ × V 4) :=
  Yarn.of (contDiff_pi.mp (contDiff_pi.mp (swirl.contDiff.comp
    ((contDiff_const (c := (2 : ℝ))).smul (retune_cd k).snd)) a) c)

/-! ## Precursor -/

def dial (t d : ℝ) (f : Shape) : Track :=
  Yarn.of (f.cd.comp ((contDiff_fst.sub (contDiff_const (c := d))).div_const t))

lemma dial_at (t d f u p) : atY (u, p) (dial t d f) = atY ((u - d) / t) f := rfl

lemma dial_rate (t d f) : rate (dial t d f) = t⁻¹ • dial t d (D f) := by
  refine Yarn.ext fun (u, p) => ?_
  rw [map_smul, dial_at, smul_eq_mul, mul_comm, ← one_div]
  exact (rate_deriv _ _ _).unique ((f.deriv _).comp u
    (((hasDerivAt_id' u).sub_const d).div_const t))

lemma dial_low {t d u} (ht : 0 < t) (h : u ≤ d - t / 4) (p) :
    atY (u, p) (dial t d ramp) = 0 :=
  ramp_low ((div_le_iff₀ ht).mpr (by rarith [h]))

lemma dial_high {t d u} (ht : 0 < t) (h : d + t / 4 ≤ u) (p) :
    atY (u, p) (dial t d ramp) = 1 :=
  ramp_high ((le_div_iff₀ ht).mpr (by rarith [h]))

lemma dial_mono {t} (ht : 0 < t) (d p) : Monotone (fun u => atY (u, p) (dial t d ramp)) :=
  fun _ _ h => ramp_mono (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) ht.le)

/-! ## Parameters for playback -/

structure Reel where
  U : ℝ
  h : ℝ
  θ : ℝ
  τ : ℝ

namespace Reel
variable (r : Reel)

def plain (U h : ℝ) : Reel := ⟨U, h, 0, U / 8⟩

def boosted (U h τ : ℝ) : Reel := ⟨U, h, 1, τ⟩

structure Ok : Prop where
  u_pos : 0 < r.U
  u_le : r.U ≤ 1 / 100
  h_pos : 0 < r.h
  h_le : r.h ≤ r.U / 8
  yaw_le : r.h ≤ yaw
  theta : r.θ ∈ Icc (0 : ℝ) 1
  tau_pos : 0 < r.τ
  tau_le : r.τ ≤ r.U / 8

def eps := r.h ^ 10
def span := r.eps ^ 2
def endTime := 10 * r.U
def solo := 2 * r.U - r.span / 2
def stop := r.τ / 4

def width := r.U / 4

def head := r.h ^ 11 •
  (dial r.width (r.U / 8) ramp - dial r.width (9 * r.U / 2) ramp)

def spur := r.h ^ 11 • r.τ • dial r.τ (r.τ / 2) ramp

def depth := r.θ • repeatKey (Yarn.of (contDiff_apply ℝ ℝ (0 : Fin 4)))

lemma depth_at (u p) : atY (u, p) r.depth = r.θ * p 0 := rfl

def intro := r.head * r.head + r.depth * r.spur * r.spur

lemma intro_at (u p) :
    atY (u, p) r.intro = (atY (u, p) r.head) ^ 2 + (r.θ * p 0) * (atY (u, p) r.spur) ^ 2 := by
  simp [intro, depth_at, sq, mul_assoc]

lemma rate_intro :
    rate r.intro =
      (2 : ℝ) • (r.head * rate r.head + r.depth * r.spur * rate r.spur) := by
  have hd : rate r.depth = 0 := by rw [depth, map_smul, rate_repeat, smul_zero]
  rw [intro, map_add, rate_mul, rate_mul, rate_mul, hd, two_smul]
  ring

def center : Bool → ℝ
  | false => 2 * r.U
  | true => 4 * r.U

def kick (k : Bool) : Kick where
  eps := r.eps
  center := r.center k
  drop := preY ((contDiff_const (c := r.h)).prodMk contDiff_id) (drop k)
  spin a c := preY ((contDiff_const (c := r.h)).prodMk contDiff_id) (spin k a c)

def beat (k) := (r.kick k).beat

lemma beat_def (k u) : r.beat k u = (u - r.center k) / r.span := rfl

lemma tune (k p) : (r.kick k).tune p = setTune (retune k (r.h, p)) := rfl

def score := ((introScore r.intro).layer (r.kick First).score).layer (r.kick Last).score

lemma lead : Lead r.score r.intro := Kick.layer_lead (Kick.layer_lead (intro_lead _) _) _

def Armed (p : V 4) := r.θ * p 0 ∈ Icc (0 : ℝ) 1

lemma armed_zero (h : r.θ = 0) (p) : r.Armed p := by simp [Armed, h]

lemma intro_nn {p} (hp : r.Armed p) (u) : 0 ≤ atY (u, p) r.intro := by
  rw [intro_at]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hp.1 (sq_nonneg _))

lemma intro_base (u p) (hp : r.θ * p 0 = 0) :
    atY (u, p) r.intro =
      (r.h ^ 11 * (atY ((u - r.U / 8) / r.width) ramp -
        atY ((u - 9 * r.U / 2) / r.width) ramp)) ^ 2 := by
  rw [intro_at, hp, zero_mul, add_zero, head, map_smul, map_sub, dial_at, dial_at, smul_eq_mul]

lemma span_eq : r.span = r.h ^ 20 := (pow_mul _ _ _).symm

variable {r} {p : V 4} {u v : ℝ}

namespace Ok
variable (h : r.Ok)
include h

lemma h_one : r.h ≤ 1 := by rarith [h.h_le, h.u_le]
lemma tau_one : r.τ ≤ 1 := by rarith [h.tau_le, h.u_le]

lemma eps_pos : 0 < r.eps := pow_pos h.h_pos _
lemma span_pos : 0 < r.span := pow_pos h.eps_pos _
lemma hp (n : ℕ) : 0 < r.h ^ n := pow_pos h.h_pos _
lemma hp_le {n : ℕ} (hn : n ≠ 0 := by decide) : r.h ^ n ≤ r.h :=
  pow_le_of_le_one h.h_pos.le h.h_one hn
lemma eps_one : r.eps ≤ 1 := (h.hp_le (n := 10)).trans h.h_one
lemma span_le : r.span ≤ r.U / 8 := by rw [span_eq]; exact (h.hp_le (n := 20)).trans h.h_le
lemma end_pos : 0 < r.endTime := by unfold endTime; rarith [h.u_pos]
lemma solo_pos : 0 < r.solo := by unfold solo; rarith [h.u_pos, h.span_le]
lemma solo_lower : 19 / 10 * r.U < r.solo := by unfold solo; rarith [h.u_pos, h.span_le]
lemma solo_upper : r.solo ≤ 2 * r.U := by unfold solo; rarith [h.span_pos]
lemma solo_end : r.solo < r.endTime := by unfold endTime; rarith [h.solo_upper, h.u_pos]
lemma stop_pos : 0 < r.stop := by unfold stop; rarith [h.tau_pos]
lemma stop_solo : r.stop ≤ r.solo := by unfold stop; rarith [h.solo_lower, h.tau_le, h.u_pos]
lemma width_pos : 0 < r.width := by unfold width; rarith [h.u_pos]

lemma fits (k) : (r.kick k).Fits := by
  refine ⟨h.eps_pos.ne', fun p => ?_⟩
  rw [tune]
  exact retune_fits ⟨h.h_pos.le, h.h_one⟩ h.yaw_le _ _

/-! ## Kick geometry -/

lemma beat_le (k x) : r.beat k u ≤ x ↔ u - r.center k ≤ x * r.span :=
  div_le_iff₀ h.span_pos
lemma le_beat (k x) : x ≤ r.beat k u ↔ x * r.span ≤ u - r.center k :=
  le_div_iff₀ h.span_pos

lemma solo_beat (hu : u ≤ r.solo) (k) : r.beat k u ≤ -(1 / 2) := by
  unfold solo at hu
  rw [h.beat_le]
  cases k <;> rw [center] <;> rarith [hu, h.u_pos]

lemma solo_low (hu : u ≤ r.solo) (k) : r.beat k u < -(1 / 4) :=
  (h.solo_beat hu k).trans_lt (by norm_num)

lemma late_beat (hu : (24 / 5) * r.U ≤ u) (k) : 1 ≤ r.beat k u := by
  rw [h.le_beat]
  cases k <;> rw [center] <;> rarith [hu, h.span_le, h.u_pos]

lemma separated (hu : |r.beat Last u| ≤ 1) : 1 < r.beat First u := by
  have l : -1 * r.span ≤ u - 4 * r.U := (h.le_beat Last _).mp (abs_le.mp hu).1
  rw [← not_le, h.beat_le]
  change ¬ u - 2 * r.U ≤ 1 * r.span
  rarith [l, h.span_le, h.u_pos]

lemma plateau {k} (hu : |r.beat k u| ≤ 1) :
    u ∈ Ioo r.U ((17 / 4) * r.U) := by
  have l := (h.le_beat k _).mp (abs_le.mp hu).1
  have v := (h.beat_le k _).mp (abs_le.mp hu).2
  cases k <;> rw [center] at l v <;> constructor <;> rarith [l, v, h.span_le, h.u_pos]

/-! ## Precursor geometry -/

lemma head_early (p) (hu : u ≤ (17 / 4) * r.U) :
    atY (u, p) r.head = r.h ^ 11 * atY (u, p) (dial r.width (r.U / 8) ramp) := by
  have l : u ≤ 9 * r.U / 2 - r.width / 4 := by unfold width; rarith [hu, h.u_pos]
  rw [head, map_smul, map_sub, dial_low h.width_pos l, sub_zero, smul_eq_mul]

lemma head_peak (p) (hu : u ≤ (17 / 4) * r.U) (hs : r.U / 4 ≤ u) :
    atY (u, p) r.head = r.h ^ 11 := by
  have l : r.U / 8 + r.width / 4 ≤ u := by unfold width; rarith [hs, h.u_pos]
  rw [h.head_early _ hu, dial_high h.width_pos l, mul_one]

lemma spur_peak (p) (hs : r.τ ≤ u) : atY (u, p) r.spur = r.h ^ 11 * r.τ := by
  have l : r.τ / 2 + r.τ / 4 ≤ u := by rarith [hs, h.tau_pos]
  rw [spur, map_smul, map_smul, dial_high h.tau_pos l, smul_eq_mul, smul_eq_mul, mul_one]

lemma mute (p) : Mute r.stop p r.intro := by
  intro u hu
  unfold stop at hu
  have l : u ≤ (17 / 4) * r.U := by rarith [hu, h.tau_le, h.u_pos]
  have l' : u ≤ r.U / 8 - r.width / 4 := by unfold width; rarith [hu, h.tau_le, h.u_pos]
  have b : u ≤ r.τ / 2 - r.τ / 4 := by rarith [hu]
  rw [intro_at, h.head_early _ l, dial_low h.width_pos l',
    spur, map_smul, map_smul, dial_low h.tau_pos b]
  simp

lemma early (hu : u ≤ r.solo) : u ≤ (17 / 4) * r.U := by rarith [hu, h.solo_upper, h.u_pos]

lemma head_range (p) (hu : u ≤ r.solo) : atY (u, p) r.head ∈ Icc 0 (r.h ^ 11) := by
  rw [h.head_early _ (h.early hu), dial_at]
  exact ⟨mul_nonneg (h.hp _).le (ramp_range _).1,
    mul_le_of_le_one_right (h.hp _).le (ramp_range _).2⟩

lemma spur_range (u p) : atY (u, p) r.spur ∈ Icc 0 (r.h ^ 11) := by
  rw [spur, map_smul, map_smul, dial_at, smul_eq_mul, smul_eq_mul]
  exact ⟨mul_nonneg (h.hp _).le (mul_nonneg h.tau_pos.le (ramp_range _).1),
    mul_le_of_le_one_right (h.hp _).le
      ((mul_le_of_le_one_right h.tau_pos.le (ramp_range _).2).trans h.tau_one)⟩

lemma intro_le (hp : r.Armed p) (hu : u ≤ r.solo) :
    atY (u, p) r.intro ≤ 2 * r.h ^ 22 := by
  rw [intro_at, two_mul, show r.h ^ 22 = (r.h ^ 11) ^ 2 from pow_mul _ 11 2]
  exact add_le_add
    (pow_le_pow_left₀ (h.head_range p hu).1 (h.head_range p hu).2 _)
    ((mul_le_of_le_one_left (sq_nonneg _) hp.2).trans
      (pow_le_pow_left₀ (h.spur_range _ _).1 (h.spur_range _ _).2 _))

lemma intro_main (hp : r.Armed p) (hu : u ≤ r.solo) (hs : r.U / 4 ≤ u) :
    r.h ^ 22 ≤ atY (u, p) r.intro := by
  rw [intro_at, h.head_peak _ (h.early hu) hs, ← pow_mul]
  exact le_add_of_nonneg_right (mul_nonneg hp.1 (sq_nonneg _))

lemma intro_fast (p) (hs : r.τ ≤ u) :
    r.θ * p 0 * (r.h ^ 11 * r.τ) ^ 2 ≤ atY (u, p) r.intro := by
  rw [intro_at, h.spur_peak _ hs]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma intro_mono (hp : r.Armed p) (l : u ≤ v) (hv : v ≤ r.solo) :
    atY (u, p) r.intro ≤ atY (v, p) r.intro := by
  have hu := l.trans hv
  rw [intro_at, intro_at]
  refine add_le_add (pow_le_pow_left₀ (h.head_range p hu).1 ?_ _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.spur_range u p).1 ?_ _) hp.1)
  · rw [h.head_early _ (h.early hu), h.head_early _ (h.early hv)]
    exact mul_le_mul_of_nonneg_left (dial_mono h.width_pos _ _ l) (h.hp _).le
  simp only [spur, map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (dial_mono h.tau_pos _ _ l) h.tau_pos.le) (h.hp _).le

lemma intro_plateau (k) (y : Cue) (hu : |r.beat k y.1| ≤ 1 / 4) (i) :
    atY y ((introScore r.intro).dot i) = 0 := by
  rcases y with ⟨u, p⟩
  have a : u ∈ Ioo _ _ := h.plateau (hu.trans (by norm_num))
  rw [intro_dot]
  cases i with
  | some _ => rfl
  | none =>
    let c := (r.h ^ 11) ^ 2 + r.θ * p 0 * (r.h ^ 11 * r.τ) ^ 2
    have he : (fun v => atY (v, p) r.intro) =ᶠ[𝓝 u] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds a] with v hv
      rw [intro_at, h.head_peak _ hv.2.le (by rarith [hv.1, h.u_pos]),
        h.spur_peak _ (by rarith [hv.1, h.u_pos, h.tau_le])]
    exact (rate_deriv r.intro u p).unique ((hasDerivAt_const u c).congr_of_eventuallyEq he)

lemma intro_late (g : r.θ = 0) (p) (hu : (24 / 5) * r.U ≤ u) : atY (u, p) r.intro = 0 := by
  have l : r.U / 8 + r.width / 4 ≤ u := by unfold width; rarith [hu, h.u_pos]
  have l' : 9 * r.U / 2 + r.width / 4 ≤ u := by unfold width; rarith [hu, h.u_pos]
  rw [intro_at, g, head, map_smul, map_sub, dial_high h.width_pos l, dial_high h.width_pos l']
  simp

/-! ## The score -/

lemma good : r.score.Good := by
  apply Kick.layer_good (Kick.layer_good (intro_good _)
    (h.fits First) (h.intro_plateau First)) (h.fits Last)
  intro y hy i
  rw [Score.dot_layer, map_add, h.intro_plateau Last y hy,
    Kick.dot_off (h.fits First).1, zero_add]
  exact lt_abs.mpr (.inl (lt_trans (by norm_num) (h.separated (hy.trans (by norm_num)))))

lemma solo_mode (p) {t : ℝ} (ht : t ≤ r.solo) : r.score.Solo t p :=
  ((intro_solo _ _ _).layer (Kick.quiet (h.fits First)
    (fun _ hu => h.solo_low (hu.le.trans ht) _))).layer
    (Kick.quiet (h.fits Last) (fun _ hu => h.solo_low (hu.le.trans ht) _))

lemma quiet (p) : r.score.Quiet r.stop p :=
  r.lead.quiet h.stop_pos (h.solo_mode _ h.stop_solo) (h.mute p)

lemma seeded : Seeded r.score.edge := Score.seeded h.stop_pos h.quiet

lemma shear_late (g : r.θ = 0) {x : X} (hu : (24 / 5) * r.U ≤ x.u) (i j) :
    r.score.edge.C i j x = 0 := by
  change atY x (playB r.score.amp panel i j) = 0
  rw [playB_apply]
  apply play_off
  intro k
  have off (b) : 1 / 4 < |(r.kick b).beat (seek x).1| :=
    lt_abs.mpr (.inl (lt_of_lt_of_le (by norm_num) (h.late_beat hu b)))
  rw [score, Score.amp_layer, Score.amp_layer, intro_amp, map_add, map_add,
    Kick.amp_off (h.fits First).1 (off _), Kick.amp_off (h.fits Last).1 (off _),
    add_zero, add_zero]
  cases k
  · exact h.intro_late g _ hu
  · rfl

lemma gauge_off (x : X) (hu : ∀ b, 1 / 4 < |r.beat b x.u|) : atY x r.score.gauge = 0 := by
  apply warp_off
  intro d
  by_cases e : d = Score.introD
  · subst d
    simp [Score.warpBase, Score.introD]
  have z : r.score.warpBase d = 0 := by
    rcases d with ⟨_|i, _|j⟩
    · exact (e rfl).elim
    all_goals rfl
  have u (b) := Kick.mat_off (h.fits b) (y := seek x) (hu b) d
  rw [Pi.sub_apply, z, sub_zero]
  simp [score, Score.layer, u, introScore, padD, e]

end Ok

/-! ## Targets realized to leading order by focusing and momentum -/

variable (r)

def pass (k u) := atY (r.beat k u) ramp

lemma pass_range (k u) : r.pass k u ∈ Icc (0 : ℝ) 1 := ramp_range _

def mass0 (u) := 1 - r.pass First u / 2 - r.pass Last u / 2

lemma mass0_range (u) : r.mass0 u ∈ Icc (0 : ℝ) 1 := by
  unfold mass0
  obtain ⟨a, b⟩ := r.pass_range First u
  obtain ⟨c, d⟩ := r.pass_range Last u
  constructor <;> rarith [a, b, c, d]

def mass (u p) := r.mass0 u + r.pass Last u * r.h ^ 21 * squash p 0 /2

def whirl (u p) :=
  (r.span * (r.pass Last u - r.pass First u) * yaw) • pole +
    (r.pass Last u * r.h ^ 21) • sp (squash p)

lemma lost (u p) : 1 - atY (u, p) r.score.loss = r.mass u p := by
  have l (k) : atY (u, p) (r.kick k).score.loss =
      r.pass k u * (1 / 2 - (retune k (r.h, p)).1 / 2) := rfl
  simp only [mass, mass0, score, Score.layer, map_add, l, First, Last, retune, introScore, map_zero]
  rarith

lemma spins (u p a c) : atY (u, p) (r.score.momentum a c) =
    swirl ((2 : ℝ) • r.whirl u p) a c := by
  have l (k) : atY (u, p) ((r.kick k).score.momentum a c) =
      r.span * (r.pass k u * swirl ((2 : ℝ) • (retune k (r.h, p)).2) a c) := rfl
  simp only [score, Score.layer, Pi.add_apply, map_add, l, First, Last, retune, introScore,
    Pi.zero_apply, map_zero, whirl, map_smul, Pi.smul_apply, smul_eq_mul, span_eq]
  rarith

lemma cd_pass (k) : ContDiff ℝ ∞ (r.pass k) :=
  ramp.cd.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma cd_mass : ContDiff ℝ ∞ (fun x : Cue => r.mass x.1 x.2) :=
  ((contDiff_const.sub (((r.cd_pass First).comp contDiff_fst).div_const _)).sub
    (((r.cd_pass Last).comp contDiff_fst).div_const _)).add
      (((((r.cd_pass Last).comp contDiff_fst).mul contDiff_const).mul
        ((contDiff_pi.mp squash_cd _).comp contDiff_snd)).div_const _)

lemma cd_whirl : ContDiff ℝ ∞ (fun x : Cue => r.whirl x.1 x.2) :=
  (((contDiff_const.mul (((r.cd_pass Last).comp contDiff_fst).sub
      ((r.cd_pass First).comp contDiff_fst))).mul contDiff_const).smul contDiff_const).add
    ((((r.cd_pass Last).comp contDiff_fst).mul contDiff_const).smul
      (contDiff_pi.mpr fun i => (contDiff_pi.mp squash_cd i.succ).comp contDiff_snd))

/-! ## Budgets

Regular budget `wide` for the full rectangle, accommodating the focusing
cost over the impulses with spikes in the time weight. Throughout,
non-angular radii are *raw*, before turning down the fader.

Also a tight precursor budget with no spikes. Here we can sharpen the
small parameter to the current amplitude itself, near its flat onset.
-/

def spike : Shape := Yarn.of (f := fun x => atY (1 / 2 - 4 * x ^ 2) ramp)
  (ramp.cd.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow _))))

lemma spike_range (u) : atY u spike ∈ Icc 0 1 := ramp_range _

lemma spike_off (hu : 1 / 2 ≤ |u|) : atY u spike = 0 := by
  have v := pow_le_pow_left₀ (by norm_num) hu 2
  rw [sq_abs] at v
  exact ramp_low (by rarith [v])

lemma spike_high (hu : |u| ≤ 1 / 4) : atY u spike = 1 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at v
  exact ramp_high (by rarith [v])

lemma spike_cost (u) : atY u (anti spike) ∈ Icc 0 2 := by
  have core (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : atY x (anti spike) ∈ Icc 0 2 := by
    refine ⟨intervalIntegral.integral_nonneg hx (fun _ _ => (spike_range _).1),
      (intervalIntegral.integral_mono hx (spike.ii ..) (g := fun _ => 1) intervalIntegrable_const
        (fun _ => (spike_range _).2)).trans ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]; rarith [hx']
  rcases le_or_gt (-1) u with l|l
  · rcases le_or_gt u 1 with g|g
    · exact core _ l g
    rw [anti_high (c := (1 / 2 : ℝ)) (by norm_num)
      (fun _ h => spike_off (h.le.trans (le_abs_self _))) (by rarith [g])]
    exact core 1 (by norm_num) le_rfl
  rw [anti_low (c := -(1 / 2 : ℝ)) (by norm_num) (fun _ h =>
    spike_off (by simpa using (neg_le_neg h.le).trans (neg_le_abs _)))
      (by rarith [l])]
  exact ⟨le_rfl, by norm_num⟩

def peaks (f : Shape) (u) := atY (r.beat First u) f + atY (r.beat Last u) f

def Gap (u) := ∀ k, 1 / 2 ≤ |r.beat k u|

def gain := (r.h ^ 12)⁻¹

open Classical in
def clock (u) := if r.Gap u then r.τ else r.τ * r.span

def height (u) := 1 + (r.gain - 1) * r.peaks spike u
def kappa := 20 * r.U

def wide : Budget where
  κ := r.kappa
  depth := 0
  dc := r.clock
  dp := 1
  ε := r.h ^ 22
  L u := u + (r.gain - 1) * (r.span * r.peaks (anti spike) u)
  ℓ := r.height
  a u := min r.eps⁻¹ (r.height u)

def tight (d : ℝ) : Budget where
  κ := r.kappa
  depth := 0
  dc := 0
  dp := 0
  ε := d
  L := id
  ℓ := 1
  a := 1

lemma tight_s (d u) : (r.tight d).s u = d := one_mul _

variable {r}

lemma Gap.clock (g : r.Gap u) : r.clock u = r.τ := ite_eq_left g

lemma Gap.height (g : r.Gap u) : r.height u = 1 := by
  simp [Reel.height, peaks, spike_off (g _)]

lemma Gap.wide (g : r.Gap u) : r.wide.s u = r.h ^ 22 := by
  change r.height u * r.h ^ 22 = _
  rw [g.height, one_mul]

namespace Ok
variable (h : r.Ok)
include h

lemma k_pos : 0 < r.kappa := by unfold kappa; rarith [h.u_pos]
lemma k_one : r.kappa ≤ 1 := by unfold kappa; rarith [h.u_le]
lemma end_le : r.endTime ≤ r.kappa := by unfold kappa endTime; rarith [h.u_pos]
lemma tau_k : r.τ ≤ r.kappa := by unfold kappa; rarith [h.tau_le, h.u_pos]
lemma span_one : r.span ≤ 1 := by rarith [h.span_le, h.u_le]

lemma gain_one : 1 ≤ r.gain := (one_le_inv₀ (h.hp 12)).mpr ((h.hp_le (n := 12)).trans h.h_one)

lemma inv_eps : 1 ≤ r.eps⁻¹ := (one_le_inv₀ h.eps_pos).mpr h.eps_one

lemma span_gain : r.span * r.gain ≤ r.h := by
  rw [span_eq, show r.h ^ 20 = r.h ^ 8 * r.h ^ 12 from pow_add r.h 8 12,
    gain, mul_inv_cancel_right₀ (h.hp 12).ne']
  exact h.hp_le

lemma gain_mul : r.gain * r.h ^ 22 = r.eps := by
  rw [show r.h ^ 22 = r.h ^ 12 * r.eps from pow_add r.h 12 10, gain,
    inv_mul_cancel_left₀ (h.hp 12).ne']

lemma peak_range (u) : r.peaks spike u ∈ Icc 0 1 := by
  rcases le_or_gt |r.beat Last u| 1 with l|l
  · have d : 1 / 2 ≤ |r.beat First u| :=
      (le_trans (by norm_num) (h.separated l).le).trans (le_abs_self _)
    rw [peaks, spike_off d, zero_add]
    exact spike_range _
  rw [peaks, spike_off ((show (1 : ℝ) / 2 ≤ 1 by norm_num).trans l.le), add_zero]
  exact spike_range _

lemma height_one (u) : 1 ≤ r.height u :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.gain_one) (h.peak_range u).1)

lemma height_le (u) : r.height u ≤ r.gain := by
  unfold height
  rarith [mul_le_of_le_one_right (sub_nonneg.mpr h.gain_one) (h.peak_range u).2]

lemma wide_low (u) : r.h ^ 22 ≤ r.wide.s u :=
  le_mul_of_one_le_left (h.hp 22).le (h.height_one u)

lemma wide_high (u) : r.wide.s u ≤ r.eps :=
  (mul_le_mul_of_nonneg_right (h.height_le u) (h.hp 22).le).trans_eq h.gain_mul

lemma wide_news (u) : 1 ≤ r.wide.a u := le_min h.inv_eps (h.height_one u)

lemma wide_hot {k} (hu : |r.beat k u| ≤ 1 / 4) :
    r.wide.s u = r.eps ∧ r.wide.a u = r.eps⁻¹ ∧ r.clock u = r.τ * r.span := by
  have pk : r.peaks spike u = 1 := by
    refine (h.peak_range u).2.antisymm ?_
    cases k
    · simpa only [peaks, First, spike_high hu] using
        (le_add_of_nonneg_right (a := (1 : ℝ)) (spike_range (r.beat Last u)).1)
    · simpa only [peaks, Last, spike_high hu] using
        (le_add_of_nonneg_left (a := (1 : ℝ)) (spike_range (r.beat First u)).1)
  have eq : r.height u = r.gain := by rw [height, pk]; rarith
  change r.height u * r.h ^ 22 = _ ∧ min _ (r.height u) = _ ∧ _
  rw [eq]
  exact ⟨h.gain_mul, min_eq_left (inv_anti₀ (h.hp 12)
    (pow_le_pow_of_le_one h.h_pos.le h.h_one (by decide))),
    ite_eq_right fun g => by rarith [hu, g k]⟩

lemma clock_low (u) : r.τ * r.span ≤ r.clock u := by
  unfold clock; split
  · exact mul_le_of_le_one_right h.tau_pos.le h.span_one
  · exact le_rfl

lemma clock_le (u) : r.clock u ≤ r.τ := by
  unfold clock; split
  · exact le_rfl
  · exact mul_le_of_le_one_right h.tau_pos.le h.span_one

lemma eps_k : r.eps ≤ r.kappa ^ 2 :=
  (pow_le_pow_of_le_one h.h_pos.le h.h_one (by decide : 2 ≤ 10)).trans
    (pow_le_pow_left₀ h.h_pos.le (by unfold kappa; rarith [h.h_le, h.u_pos]) 2)

lemma wide_deriv (u) : HasDerivAt r.wide.L (r.height u) u := by
  have d (k) : HasDerivAt (fun v => atY (r.beat k v) (anti spike))
      (atY (r.beat k u) spike * r.span⁻¹) u := by
    have dy := (anti spike).deriv (r.beat k u)
    rw [D_anti] at dy
    exact dy.comp u ((r.kick k).beat_deriv u)
  have dp := (d First).add (d Last)
  rw [← add_mul] at dp
  have dv := dp.const_mul r.span
  rw [mul_comm _ r.span⁻¹, mul_inv_cancel_left₀ h.span_pos.ne'] at dv
  exact (hasDerivAt_id' u).add (dv.const_mul (r.gain - 1))

lemma wide_ok : r.wide.Ok r.endTime := by
  refine ⟨h.k_pos, (h.hp 22).le, zero_le_one, fun u hu => ?_⟩
  refine ⟨h.height_one u, h.wide_deriv u, ?_, (h.wide_high u).trans h.eps_k,
    (mul_pos h.tau_pos h.span_pos).le.trans (h.clock_low u), ?_,
    ⟨zero_le_one.trans (h.wide_news u), min_le_right ..⟩, ?_⟩
  · have c : r.peaks (anti spike) u ∈ Icc 0 4 :=
      ⟨add_nonneg (spike_cost _).1 (spike_cost _).1,
        (add_le_add (spike_cost _).2 (spike_cost _).2).trans (by norm_num)⟩
    change u + (r.gain - 1) * (r.span * _) ∈ Icc 0 r.kappa
    rw [← mul_assoc, mul_comm _ r.span]
    have e := mul_nonneg h.span_pos.le (sub_nonneg.mpr h.gain_one)
    have l : r.span * (r.gain - 1) ≤ r.h := by rarith [h.span_pos, h.span_gain]
    refine ⟨add_nonneg hu.1 (mul_nonneg e c.1),
      (add_le_add hu.2 (mul_le_mul l c.2 c.1 h.h_pos.le)).trans ?_⟩
    unfold kappa endTime; rarith [h.h_le, h.u_pos]
  · change r.clock u * r.height u ≤ r.kappa
    by_cases g : r.Gap u
    · rw [g.clock, g.height, mul_one]; exact h.tau_k
    rw [clock, ite_eq_right g, mul_assoc]
    exact (mul_le_of_le_one_right h.tau_pos.le
      (((mul_le_mul_of_nonneg_left (h.height_le u) h.span_pos.le).trans h.span_gain).trans
        h.h_one)).trans h.tau_k
  · exact (mul_le_mul (min_le_left ..) (h.wide_high u)
      ((h.hp 22).le.trans (h.wide_low u)) (zero_le_one.trans h.inv_eps)).trans_eq
        (inv_mul_cancel₀ h.eps_pos.ne')

lemma tight_ok (hp : r.Armed p) (hu : u ≤ r.solo) :
    (r.tight (atY (u, p) r.intro)).Ok u := by
  refine ⟨h.k_pos, r.intro_nn hp _, le_rfl, fun z hz => ?_⟩
  have l : (r.tight (atY (u, p) r.intro)).s z ≤ r.kappa ^ 2 := by
    rw [tight_s]
    have le : 2 * r.h ^ 22 ≤ r.eps := by
      rw [show r.h ^ 22 = r.h ^ 12 * r.eps from pow_add r.h 12 10, ← mul_assoc]
      exact mul_le_of_le_one_left h.eps_pos.le
        (by rarith [h.hp_le (n := 12), h.h_le, h.u_le])
    exact (h.intro_le hp hu).trans (le.trans h.eps_k)
  refine ⟨le_rfl, hasDerivAt_id' z, ⟨hz.1, hz.2.trans (hu.trans
      (h.solo_end.le.trans h.end_le))⟩, l, le_rfl, ?_, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · exact (zero_mul _).trans_le h.k_pos.le
  · exact (one_mul _).trans_le (l.trans (pow_le_one₀ h.k_pos.le h.k_one))

/-! ## Delivered data in the gaps -/

lemma gap_solo (hu : u ≤ r.solo) : r.Gap u :=
  fun k => (show 1 / 2 ≤ -r.beat k u by rarith [h.solo_beat hu k]).trans (neg_le_abs _)

omit h in
lemma pass_low {k} (hu : r.beat k u ≤ -(1 / 2)) :
    ∀ᶠ v in 𝓝 u, r.pass k v = 0 :=
  ((Kick.beat_deriv (r.kick k) u).continuousAt.eventually
    (gt_mem_nhds (hu.trans_lt (by norm_num : -(1 / 2 : ℝ) < -(1 / 4))))).mono
      fun _ l => ramp_low l.le

omit h in
lemma pass_high {k} (hu : 1 / 2 ≤ r.beat k u) :
    ∀ᶠ v in 𝓝 u, r.pass k v = 1 :=
  ((Kick.beat_deriv (r.kick k) u).continuousAt.eventually
    (lt_mem_nhds ((by norm_num : (1 : ℝ) / 4 < 1 / 2).trans_le hu))).mono
      fun _ l => ramp_high l.le

lemma pre (hu : u ≤ r.solo) :
    ∀ᶠ v in 𝓝 u, ∀ p, r.mass v p = 1 ∧ r.whirl v p = 0 := by
  filter_upwards [pass_low (h.solo_beat hu First), pass_low (h.solo_beat hu Last)] with _ a b p
  simp [mass, mass0, whirl, a, b]

lemma mid (hl : 2 * r.U + r.span ≤ u) (hg : u ≤ 4 * r.U - r.span) :
    r.Gap u ∧ ∀ᶠ v in 𝓝 u, ∀ p, r.mass v p = 1 / 2 ∧ r.whirl v p = r.span • (-yaw • pole) := by
  have l : 1 / 2 ≤ r.beat First u := by
    rw [h.le_beat]; change _ ≤ u - 2 * r.U; rarith [hl, h.span_pos]
  have g : r.beat Last u ≤ -(1 / 2) := by
    rw [h.beat_le]; change u - 4 * r.U ≤ _; rarith [hg, h.span_pos]
  constructor
  · rintro (_|_)
    · exact l.trans (le_abs_self _)
    · exact (show 1 / 2 ≤ -r.beat Last u by rarith [g]).trans (neg_le_abs _)
  filter_upwards [pass_high l, pass_low g] with _ a b p
  norm_num [mass, mass0, whirl, a, b, smul_smul]

lemma tail (hu : 4 * r.U + r.span ≤ u) :
    r.Gap u ∧ ∀ᶠ v in 𝓝 u, ∀ p, ‖p‖ ≤ 1 →
      r.mass v p = r.h ^ 21 * p 0 / 2 ∧ r.whirl v p = r.h ^ 21 • sp p := by
  have l (k) : 1 / 2 ≤ r.beat k u := by
    rw [h.le_beat]
    cases k <;> rw [center] <;> rarith [hu, h.span_pos, h.u_pos]
  refine ⟨fun k => (l k).trans (le_abs_self _), ?_⟩
  filter_upwards [pass_high (l First), pass_high (l Last)] with _ a b p hp
  norm_num [mass, mass0, whirl, a, b, squash_eq hp]

end Ok
end Reel

/-! ## Uniform budgets for this family -/

namespace Playback

structure Sample where
  r : Reel
  valid : r.Ok
  x : X
  pos : 0 ≤ x.u
  face : face r.endTime x
  b : Budget
  mode : b = r.wide ∨
    (∃ v, x.u ≤ v ∧ v ≤ r.solo ∧ r.Armed x.par ∧ b = r.tight (atY (v, x.par) r.intro))

namespace Sample
variable (i : Sample)

lemma ok : i.b.Ok i.x.u := by
  rcases i.mode with e|⟨_, l, g, a, e⟩
  · rw [e]; exact i.valid.wide_ok.shorter i.face.1.le
  rw [e]; exact (i.valid.tight_ok a g).shorter l

lemma kappa : i.b.κ = i.r.kappa := by
  rcases i.mode with e|⟨_, _, _, _, e⟩ <;> rw [e] <;> rfl

instance : Console Sample where
  raw := b
  place := x
  nonneg := pos
  frame i := i.face.2.1.le
  ok := ok
  small i := i.kappa.trans_le i.valid.k_one
  news i := by
    rcases i.mode with e|⟨_, _, _, _, e⟩
    · rw [e]; exact i.valid.wide_news _
    rw [e]; exact le_rfl

lemma replays (f : Reel → Track) : Replays (fun y : Sample => f y.r) := by
  intro s z hz
  let k : Sample := {s with
    x := (z, s.x.2)
    pos := hz.1
    face := ⟨hz.2.trans_lt s.face.1, s.face.2⟩
    mode := by
      rcases s.mode with e|⟨_, l, g, a, e⟩
      · exact .inl e
      · exact .inr ⟨_, hz.2.trans l, g, a, e⟩ }
  exact ⟨k, rfl, rfl, rfl⟩

lemma tick_le : |tick i| ≤ i.r.τ := by
  rw [tick, abs_of_nonneg (raw_at i).clock0]
  change i.b.dc i.x.u ≤ _
  rcases i.mode with e|⟨_, _, _, _, e⟩
  · rw [e]; exact i.valid.clock_le _
  rw [e]; exact i.valid.tau_pos.le

lemma pitch_range : pitch i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨i.ok.dp, ?_⟩
  change i.b.dp ≤ _
  rcases i.mode with e|⟨_, _, _, _, e⟩
  · rw [e]; exact le_rfl
  rw [e]; exact zero_le_one

def base (s : Sample) := s.r.h ^ 11

lemma base_pos : 0 < i.base := i.valid.hp _
lemma base_sq : i.base * i.base = i.r.h ^ 22 := (pow_add _ 11 11).symm

lemma choice : i.r.h ^ 22 ≤ signal i ∨ tick i = 0 ∧ pitch i = 0 ∧ i.r.Armed i.x.par ∧
    atY (seek i.x) i.r.intro ≤ signal i := by
  change _ ≤ i.b.s i.x.u ∨ i.b.dc i.x.u = 0 ∧ i.b.dp = 0 ∧ _ ∧ _ ≤ i.b.s i.x.u
  rcases i.mode with e|⟨_, l, g, a, e⟩
  · left; rw [e]; exact i.valid.wide_low _
  right
  rw [e, Reel.tight_s]
  exact ⟨rfl, rfl, a, i.valid.intro_mono a l g⟩

lemma hot (k) (hu : |i.r.beat k i.x.u| ≤ 1 / 4) :
    i.r.eps ≤ signal i ∧ i.r.eps⁻¹ ≤ burst i ∧ |tick i / i.r.span| ≤ 1 := by
  change _ ≤ i.b.s i.x.u ∧ _ ≤ i.b.a i.x.u ∧ |i.b.dc i.x.u / _| ≤ _
  rcases i.mode with e|⟨_, l, g, _, _⟩
  · rw [e]
    obtain ⟨v, w, c⟩ := i.valid.wide_hot hu
    refine ⟨v.ge, w.ge, ?_⟩
    change |i.r.clock i.x.u /i.r.span| ≤ _
    rw [c, mul_div_cancel_right₀ _ i.valid.span_pos.ne', abs_of_pos i.valid.tau_pos]
    exact i.valid.tau_one
  have := le_trans (i.valid.gap_solo (l.trans g) k) hu
  norm_num at this

lemma carry (k) (hu : -(1 / 4) ≤ i.r.beat k i.x.u) : i.r.span ≤ soft i := by
  rcases i.mode with e|⟨_, l, g, _, _⟩
  · apply Real.le_sqrt_of_sq_le
    change _ ≤ i.b.s i.x.u
    rw [e, i.r.span_eq, ← pow_mul]
    exact (pow_le_pow_of_le_one i.valid.h_pos.le i.valid.h_one
      (by decide : 22 ≤ 20 * 2)).trans (i.valid.wide_low _)
  exact ((i.valid.solo_low (l.trans g) k).not_ge hu).elim

abbrev Tag := ℝ × ℝ × V 4

def tag (i : Sample) (u : ℝ) : Tag := (u, pitch i, i.x.par)

def region := (Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : V 4) 2)

lemma compact : IsCompact region :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

lemma mem {u} (hu : u ∈ Icc (0 : ℝ) 1) : i.tag u ∈ region :=
  ⟨hu, i.pitch_range, by simpa [Metric.mem_closedBall, tag] using i.face.2.2.le⟩

def read (z : Tag × Cue) : ℝ × V 4 := (z.1.1, z.1.2.2 + z.1.2.1 • z.2.2)

lemma cd_read : ContDiff ℝ ∞ read :=
  contDiff_fst.fst.prodMk
    (contDiff_fst.snd.snd.add (contDiff_fst.snd.fst.smul contDiff_snd.snd))

def instrument (k) : ConsoleKick (fun s : Sample => s.r.kick k) Tag where
  fits s := s.valid.fits k
  range s := ⟨s.valid.eps_pos, s.valid.eps_one⟩
  hot s := s.hot k
  carry s := s.carry k
  region := region
  compact := compact
  tag s := s.tag s.r.h
  mem s := s.mem ⟨s.valid.h_pos.le, s.valid.h_one⟩
  drop := preY cd_read (drop k)
  spin a c := preY cd_read (spin k a c)
  drop_eq _ _ := rfl
  spin_eq _ _ _ _ := rfl

lemma depth : Hear 1 1 (fun s : Sample => s.r.depth) :=
  model compact (F := fun z => (read z).1 * (read z).2 0)
    (cd_read.fst.mul (contDiff_pi.mp cd_read.snd _))
    (fun s => ⟨_, s.mem s.valid.theta, Eventually.of_forall fun _ => rfl⟩)

lemma dialed (t d : Sample → ℝ) (ht : ∀ s, s.r.τ ≤ t s) {f : Shape} (hf : Saturates f) :
    Hear 1 1 (fun s => dial (t s) (d s) f) := by
  apply model stops_compact (f.cd.comp (contDiff_fst.fst.add
    (contDiff_fst.snd.mul contDiff_snd.fst)))
  intro s
  have pos : 0 < t s := s.valid.tau_pos.trans_le (ht _)
  have l : |tick s / t s| ≤ 1 := by
    rw [abs_div, abs_of_pos pos]
    exact (div_le_one pos).mpr (s.tick_le.trans (ht s))
  obtain ⟨z, hz, u⟩ := saturate (a := (s.x.u - d s) / t s) (fun _ => l)
  refine ⟨z, hz, u.mono fun y hy => ?_⟩
  rw [view_apply, dial_at]
  change atY ((s.x.u + tick s * y.1 - d s) / t s) f = _
  rw [show (s.x.u + tick s * y.1 - d s) / t s = (s.x.u - d s) / t s + tick s / t s * y.1 by rarith]
  exact hy f hf

lemma head_dial {f : Shape} (hf : Saturates f) : Hear 1 1 (fun s : Sample =>
    dial s.r.width (s.r.U / 8) f - dial s.r.width (9 * s.r.U / 2) f) := by
  have t (s : Sample) : s.r.τ ≤ s.r.width := by
    unfold Reel.width; rarith [s.valid.tau_le, s.valid.u_pos]
  exact (dialed _ (fun s => s.r.U / 8) t hf).sub (dialed _ (fun s => 9 * s.r.U / 2) t hf)

lemma spur_dial {f : Shape} (hf : Saturates f) : Hear 1 1 (fun s : Sample =>
    dial s.r.τ (s.r.τ / 2) f) :=
  dialed _ _ (fun _ => le_rfl) hf

lemma head : Hear 1 base (fun s : Sample => s.r.head) :=
  (head_dial saturates_ramp).scale base fun s => by simp [abs_of_pos s.base_pos]

lemma spur : Hear 1 base (fun s : Sample => s.r.spur) :=
  ((spur_dial saturates_ramp).scale (fun s => s.r.τ) (v := 1)
    (fun s => by simpa [abs_of_pos s.valid.tau_pos] using s.valid.tau_one)).scale base
      fun s => by simp [abs_of_pos s.base_pos]

lemma head_rate : Hear 1 1 (fun s : Sample => rate s.r.head) := by
  simp only [Reel.head, map_smul, map_sub, dial_rate, ← smul_sub, smul_smul]
  refine (head_dial short_D_ramp.saturates).scale
    (fun s => s.r.h ^ 11 * s.r.width⁻¹) (fun s => ?_)
  rw [← div_eq_mul_inv, abs_of_pos (div_pos (s.valid.hp 11) s.valid.width_pos),
    Pi.one_apply, mul_one]
  exact (div_le_one s.valid.width_pos).mpr
    ((s.valid.hp_le (n := 11)).trans (by unfold Reel.width; rarith [s.valid.h_le, s.valid.u_pos]))

lemma spur_rate : Hear 1 1 (fun s : Sample => rate s.r.spur) := by
  simp only [Reel.spur, map_smul, dial_rate]
  simp_rw [show ∀ (s : Sample) (f : Track), s.r.τ • s.r.τ⁻¹ • f = f from
    fun s f => smul_inv_smul₀ s.valid.tau_pos.ne' _]
  exact (spur_dial short_D_ramp.saturates).scale base
    fun s => by
      simp only [abs_of_pos s.base_pos, Pi.one_apply, mul_one]
      exact (s.valid.hp_le (n := 11)).trans s.valid.h_one

lemma precursor : Hear 3 signal (fun s : Sample => s.r.intro) := by
  apply trim_flat (w := fun s => base s * base s)
  · exact ((head.mul head).up 3).add ((spur.left depth).mul spur)
  intro s
  rw [s.base_sq]
  rcases s.choice with h|⟨t, p, a, l⟩
  · exact .inl h
  exact .inr ⟨t, p, (abs_of_nonneg (s.r.intro_nn a s.x.u)).trans_le l⟩

lemma trim_soft {n : ℕ} {f : Sample → Track} (h : Hear n base f)
    (l : ∀ s, s.r.Armed s.x.par →
      (atY (seek s.x) (f s)) ^ 2 ≤ atY (seek s.x) s.r.intro) : Hear n soft f := by
  apply trim_flat h
  intro s
  rcases s.choice with g|⟨t, p, a, e⟩
  · exact .inl (Real.le_sqrt_of_sq_le (by rw [sq, s.base_sq]; exact g))
  exact .inr ⟨t, p, Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (l s a).trans e)⟩

lemma loudness : Hear 3 soft (fun s : Sample => rate s.r.intro) := by
  have a : Hear 1 soft (fun s : Sample => s.r.head) := by
    apply trim_soft head
    intro s h
    rw [seek, Reel.intro_at]
    exact le_add_of_nonneg_right (mul_nonneg h.1 (sq_nonneg _))
  have b : Hear 2 soft (fun s : Sample => s.r.depth * s.r.spur) := by
    apply trim_soft (spur.left depth)
    intro s h
    rw [seek, Reel.intro_at, map_mul, Reel.depth_at, mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one h.1 h.2 (by decide)) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  simp_rw [Reel.rate_intro]
  exact (((a.right head_rate).up 3).add (b.right spur_rate)).smul 2

lemma tame : Tame (fun s : Sample => s.r.score) :=
  ((Tame.intro (precursor.up 8) (loudness.up 8) (replays Reel.intro)).layer
    (instrument First).tame).layer (instrument Last).tame

end Sample
end Playback

/-! ## Uniform series solutions -/

structure Player where
  engine : SeriesEngine
  M : ℝ
  large : 1 ≤ M
  knob : ℕ → ℝ
  knob_mem j : knob j ∈ Ioc (0 : ℝ) 1
  levels j (i : Playback.Sample) : Levels M i.r.score (fader i.b j (knob j)) i.x

lemma player [SeriesAPI] : Nonempty Player := by
  obtain ⟨e⟩ := SeriesAPI.engine
  obtain ⟨M, g, h⟩ := ((eventually_ge_atTop 1).and Playback.Sample.tame.levels).exists
  choose d hd hk using fun j =>
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and (h j)).exists
  exact ⟨e, M, g, d, hd, hk⟩

namespace Player
variable (m : Player)

def k := m.engine.k m.M
lemma k_pos : 0 < m.k := m.engine.k_pos m.M m.large

def pack (r : Reel) := m.engine.solve r.score.edge

structure Ready (r : Reel) : Prop where
  ok : r.Ok
  scale : r.kappa ≤ m.k

def fade (j) (b : Budget) := fader b j (m.knob j)
def cost (j) := m.engine.K m.M j

structure Audio (r : Reel) (y : Y) (b : Budget) : Prop where
  edge j : Levels m.M r.score (m.fade j b) y.1
  series j : PackBound (m.cost j) r.score.edge (m.pack r) (m.fade j b) y

variable {m} {r s : Reel} {t : ℝ} {x : X} {y : Y}

namespace Ready
variable (h : m.Ready r)
include h

lemma levels (j) (hu : 0 ≤ x.u) (hx : face r.endTime x) :
    Levels m.M r.score (m.fade j r.wide) x :=
  m.levels j ⟨_, h.ok, x, hu, hx, _, .inl rfl⟩

lemma runs_until (ht : 0 < t) (le : t ≤ r.endTime) :
    Runs m.M m.k t r.score.edge := by
  refine ⟨h.ok.seeded, ht, fun j => ?_⟩
  have d := m.knob_mem j
  refine ⟨m.fade j r.wide, rfl, h.scale, fader_ok (h.ok.wide_ok.shorter le) _ d,
    mul_pos d.1 zero_lt_one, ?_, fun x hu hx => ?_⟩
  · exact ⟨_, mul_pos d.1 (mul_pos h.ok.tau_pos h.ok.span_pos),
      fun u _ => mul_le_mul_of_nonneg_left (h.ok.clock_low u) d.1.le⟩
  exact (h.levels j hu ⟨hx.1.trans_le le, hx.2⟩).edge

lemma runs : Runs m.M m.k r.endTime r.score.edge :=
  h.runs_until h.ok.end_pos le_rfl

lemma sound {b : Budget} (hu : 0 ≤ y.u) (hy : box r.endTime y)
    (hk : b.κ ≤ m.k) (hb : b.Ok y.u)
    (hl : ∀ j, ∀ u ∈ Icc 0 y.u, Levels m.M r.score (m.fade j b) (u, y.frame, y.par)) :
    m.Audio r y b where
  edge j := hl j y.u ⟨hu, le_rfl⟩
  series j := m.engine.estimate m.large h.runs y hu hy (m.fade j b) hk
    (fader_ok hb _ (m.knob_mem j)) (fun u hz => (hl j u hz).edge)

lemma wide (hu : 0 ≤ y.u) (hy : box r.endTime y) : m.Audio r y r.wide :=
  h.sound hu hy h.scale (h.ok.wide_ok.shorter hy.1.1.le) fun j _ l =>
    h.levels j l.1 ⟨l.2.trans_lt hy.1.1, hy.1.2⟩

lemma tight (hu : 0 ≤ y.u) (hy : box r.solo y) (ha : r.Armed y.par) :
    m.Audio r y (r.tight (atY (y.u, y.par) r.intro)) :=
  have t := hy.1.1.trans h.ok.solo_end
  h.sound hu ⟨⟨t, hy.1.2⟩, hy.2⟩ h.scale (h.ok.tight_ok ha hy.1.1.le) fun j u l =>
    m.levels j ⟨_, h.ok, (u, y.frame, y.par), l.1, ⟨l.2.trans_lt t, hy.1.2⟩, _,
      .inr ⟨y.u, l.2, hy.1.1.le, ha, rfl⟩⟩

lemma compare {l : Link} {P Q} (g : m.Ready s) (hr : l.t ≤ r.endTime) (hs : l.t ≤ s.endTime)
    (hc : l.Compare r.score s.score P Q)
    (hp : y.par = l.p) (hy : box l.t y) (hz : box l.t (reframe l.A l.O l.q y.1, y.v)) :
    Pack.MatchAt l.O y (reframe l.A l.O l.q y.1, y.v) (m.pack r) (m.pack s) :=
  m.engine.equiv m.large (h.runs_until l.pos hr) (g.runs_until l.pos hs)
    _ _ _ _ l.orth hc.frames y hp hy hz

lemma canonical : Canonical r.endTime r.score.edge (m.pack r) where
  toSeriesResult := m.engine.result m.large h.runs
  toSeeded := h.ok.seeded
  pos := h.ok.end_pos
  law _ hR := r.score.good_law h.ok.good hR
  turn _ ho _ _ _ p hy hR :=
    h.compare h le_rfl le_rfl (Link.right_compare r.score h.ok.end_pos p ho) rfl hy
      ⟨⟨hy.1.1, (hR.turn_valid ho).norm_lt, hy.1.2.2⟩, hy.2⟩

end Ready

/-! ## Pointwise consequences and positive axial rate

Rather than only using asymptotic O-bounds for the drift, we take U sufficiently
small here. The threshold will work uniformly for all our subsequent choices,
including boosted data.
-/

structure Scale (m : Player) (U : ℝ) : Prop where
  pos : 0 < U
  small : U ≤ 1 / 100
  scale : 20 * U ≤ m.k
  gauge : m.M * (20 * U) ≤ 1 / 100
  series : |m.cost 1| * (20 * U) ≤ 1 / 100

lemma scale_eventually (m : Player) : ∀ᶠ U in 𝓝[>] 0, m.Scale U := by
  have c (x : ℝ) {l : ℝ} (p : 0 < l) : ∀ᶠ U in 𝓝[>] (0 : ℝ), x * (20 * U) ≤ l :=
    ((continuous_const.mul (continuous_const.mul continuous_id)).continuousAt
      |>.continuousWithinAt).eventually (ge_mem_nhds (by simpa using p))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num), c 1 m.k_pos,
    c m.M (show (0 : ℝ) < 1 / 100 by norm_num), c |m.cost 1| (show (0 : ℝ) < 1 / 100 by norm_num)]
    with _ s h h' h''
  exact ⟨s.1, s.2, by simpa using h, h', h''⟩

structure Small (m : Player) (r : Reel) : Prop where
  ok : r.Ok
  scale : m.Scale r.U

lemma Small.ready (h : m.Small r) : m.Ready r := ⟨h.ok, h.scale.scale⟩

def enlarge (a : Test) : Y →L[ℝ] Y :=
  (resizeX a.dc a.dp).prodMap (ContinuousLinearMap.id ℝ ℝ)

lemma norm_eq (a y f) : Test.norm a y f = jnorm a.depth (fun z => f (y + enlarge a z)) 0 := rfl

lemma test_val (a : Test) (y f) : |f y| ≤ a.norm y f := by
  rw [norm_eq]
  simpa using norm_le_jnorm a.depth (fun z => f (y + enlarge a z)) 0

lemma test_dv {a : Test} {f : Bulk} (ha : 1 ≤ a.depth) (hf : DifferentiableAt ℝ f y) :
    |dv f y| ≤ a.norm y f := by
  have d : HasFDerivAt (fun z => f (y + enlarge a z))
      ((fderiv ℝ f y).comp (enlarge a)) 0 :=
    (show HasFDerivAt f (fderiv ℝ f y) (y + enlarge a 0) by simpa using hf.hasFDerivAt).comp 0
      ((enlarge a).hasFDerivAt.const_add y)
  have e : enlarge a (0, 1) = (0, 1) := Prod.ext (map_zero (resizeX a.dc a.dp)) rfl
  rw [dv, ←e]
  change ‖((fderiv ℝ f y).comp (enlarge a)) (0, 1)‖ ≤ _
  rw [← d.fderiv, norm_eq]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq
    (show _ * ‖((0, 1) : Y)‖ = _ by simp [Prod.norm_def])).trans (fderiv_le_jnorm ha)

namespace Small
variable (h : m.Small r)
include h

lemma gauge (hx : face r.endTime x) : |atY x r.score.gauge| ≤ 1 / 100 := by
  rcases le_or_gt 0 x.u with l|l
  · have v := (h.ready.levels 1 l hx).gauge.val
    refine v.trans ?_
    change m.M * (r.kappa * r.wide.s _) ≤ _
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans m.large) h.ok.k_pos.le)
      ((h.ok.wide_high _).trans h.ok.eps_one)).trans h.scale.gauge
  rw [(h.ok.solo_mode x.par le_rfl).gauge_off (l.trans h.ok.solo_pos)]
  norm_num

lemma diag (hy : box r.endTime y) (i) : 0 < (m.pack r).H i i y := by
  rcases le_or_gt 0 y.u with l|l
  · have v := (test_val ..).trans (((h.ready.wide l hy).series 1).H i i)
    rw [rd, ite_eq_left rfl] at v
    have g : |(m.pack r).H i i y - 1| ≤ 1 / 100 :=
      v.trans ((mul_le_mul (le_abs_self _) ((h.ok.wide_high y.u).trans
        (h.ok.eps_k.trans (pow_le_of_le_one h.ok.k_pos.le h.ok.k_one (by decide))))
        ((h.ok.hp 22).le.trans (h.ok.wide_low y.u)) (abs_nonneg _)).trans h.scale.series)
    rarith [(abs_le.mp g).1]
  rw [(h.ready.canonical.still hy l.le).H]
  simp [rd]

lemma j_echo (hu : x.u < r.solo) (i) :
    r.score.edge.j i x = atY x (r.score.echo i) := by
  have e (a c) : atY x (run (r.score.momentum a c)) = 0 :=
    (h.ok.solo_mode _ le_rfl).mom _ _ _ hu
  change atY x (r.score.mesh.j i) = _
  simp [Score.mesh, carry, drag, Finset.sum_apply, e]

end Small

/-- The high-order remainder in the expansion of Q (as in `PackBound`). -/
def error (m : Player) (r : Reel) (i) :=
  (m.pack r).Q i + Y.v * liftBase (r.score.edge.c i) +
    algebraMap ℝ Bulk (2 / 3) * Y.v ^ 2 * liftBase (r.score.edge.j i)

lemma lift_diff (f : Base) (hf : Silk f) (y : Y) :
    DifferentiableAt ℝ (liftBase f) y :=
  (hf.diff _).comp _ differentiableAt_fst

lemma Ready.error_diff (h : m.Ready r) (hy : box r.endTime y) (i) :
    DifferentiableAt ℝ (m.error r i) y :=
  ((((h.canonical.smooth hy).Q i).differentiableAt (by simp)).add
    (differentiableAt_snd.mul (lift_diff _ (r.score.mesh.c i).cd y))).add
      (((differentiableAt_const _).mul (differentiableAt_snd.pow _)).mul
        (lift_diff _ (h.ok.seeded.smoothJ i) y))

lemma v_deriv {f : Bulk} (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun v => f (y.1, v)) (dv f y) y.v :=
  hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))

namespace Small
variable (h : m.Small r)
include h

lemma solo_error (hu : 0 ≤ y.u) (hy : box r.solo y) (ha : r.Armed y.par)
    (i) :
    let t := 1 / 100 * atY (y.u, y.par) r.intro
    |m.error r i y| ≤ t ∧ |dv (m.error r i) y| ≤ t ∧ |r.score.edge.j i y.1| ≤ t := by
  let d := atY (y.u, y.par) r.intro
  have d0 : 0 ≤ d := r.intro_nn ha _
  have v := h.ready.tight hu hy ha
  have e := ((v.series 1).Q i).trans
    (show m.cost 1 * r.kappa * (r.tight d).s y.u ≤ 1 / 100 * d from by
      rw [Reel.tight_s]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self _) h.ok.k_pos.le).trans h.scale.series) d0)
  have hb : box r.endTime y :=
    ⟨⟨hy.1.1.trans h.ok.solo_end, hy.1.2⟩, hy.2⟩
  refine ⟨(test_val ..).trans e, ?_, ?_⟩
  · refine le_trans (test_dv ?_ (h.ready.error_diff hb i)) e
    exact le_rfl
  rw [h.j_echo hy.1.1]
  refine ((v.edge 1).echo i).val.trans ?_
  change m.M * (r.kappa * (r.tight d).s _) ≤ _
  rw [← mul_assoc, Reel.tight_s]
  exact mul_le_mul_of_nonneg_right h.scale.gauge d0

lemma rate_formula (hy : box r.endTime y) (i) :
    HasDerivAt (fun v => v * (m.pack r).Q i (y.1, v))
      (m.error r i y + y.v * dv (m.error r i) y - 2 * y.v * r.score.edge.c i y.1
        - 2 * y.v ^ 2 * r.score.edge.j i y.1) y.v := by
  let V := hasDerivAt_id' y.v
  let C := r.score.edge.c i y.1
  let J := r.score.edge.j i y.1
  have e := (V.mul ((v_deriv (h.ready.error_diff hy i)).sub (V.mul_const C)
    |>.sub (((V.pow 2).const_mul (2 / 3)).mul_const J)))
  have f (v) : m.error r i (y.1, v) - v * C - 2 / 3 * v ^ 2 * J = (m.pack r).Q i (y.1, v) := by
    change _ + v * C + 2 / 3 * v ^ 2 * J -_ - _ = _
    rarith
  convert e using 1 <;> try rfl
  · funext v; exact congrArg (v*·) (f v).symm
  dsimp [C, J]
  rarith

/-- Positive radial opening on the equator: the axial frame component of vQ
has radial derivative at least a tenth of the precursor amplitude. -/
lemma opens (hy : box r.solo y) (ha : r.Armed y.par) (hR : y.frame.Valid)
    (he : y.frame 0 2 = 0) {i} (hi : atY y.1 (hoop 0 1 i) = 1) (hv : 1 / 4 ≤ y.v) :
    ∃ d, atY (y.u, y.par) r.intro / 10 ≤ d ∧
      HasDerivAt (fun v => v * (m.pack r).Q i (y.1, v)) d y.v := by
  have hb : box r.endTime y := ⟨⟨hy.1.1.trans h.ok.solo_end, hy.1.2⟩, hy.2⟩
  rcases le_or_gt 0 y.u with l|l
  · refine ⟨_, ?_, h.rate_formula hb i⟩
    rw [(h.ok.solo_mode _ le_rfl).shear hy.1.1, beacon_c hR he, hi, r.lead.amp]
    have nn := r.intro_nn ha y.u
    obtain ⟨a, b, c⟩ := h.solo_error l hy ha i
    have v : 0 ≤ y.v := by rarith [hv]
    have v1 : y.v ≤ 1 := le_trans (abs_lt.mp hy.2).2.le (by norm_num)
    have b' := (mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans b) v).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) nn) v1)
    have c' := (mul_le_mul_of_nonneg_left ((abs_le.mp c).2) (sq_nonneg y.v)).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) nn) (pow_le_one₀ v v1))
    rw [show seek y.1 = (y.u, y.par) from rfl]
    rarith [(abs_le.mp a).1, b', c', nn, mul_le_mul_of_nonneg_right hv nn]
  rw [h.ok.mute _ _ (l.trans h.ok.stop_pos)]
  refine ⟨0, by norm_num, (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_⟩
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hb.2)] with v hv'
  exact (congrArg (v*·) ((h.ready.canonical.still
    (y := (y.1, v)) ⟨hb.1, hv'⟩ l.le).Q i)).trans (mul_zero _)

end Small
end Player
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile
