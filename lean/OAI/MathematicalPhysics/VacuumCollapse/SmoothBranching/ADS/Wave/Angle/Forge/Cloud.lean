module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge.Survey
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Dyads, shells and clouds

Reflecting proof of angular synthesis (ADS `isynth`). Internal to the
proof of the solver.

* Indexing geometric series in K.
* Shells and their windows.
* Latitude localization: a counting estimate for interacting strips.
* Envelopes for the cloud estimate.
* Concentration on longitude circles.
* The cloud estimate itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KTropic ZoomCalc.ZMerge ZoomCalc.ZRead KArith

section
open ZoomCalc

/-! ## Indexing -/

variable [Request] [Design] [Block]

section

abbrev ticks (b : K) := gridBoxZ 0 b

theorem mem_ticks {b x : K} : x ∈ (ticks b).set ↔ IntK x ∧ 0 ≤ x ∧ x ≤ b :=
  mem_gridBoxZ_set_k

def oct (n : K) := (n.log / K.log 2).floor

/-- Ticks starting at zero, through the last i with 2^i ≤ n.
Use for n ≥ 1. -/
abbrev steps (n : K) := ticks (oct n)

def Ok (x : K) := ExpOK (x * K.log 2)

variable {x y m n : K}

theorem Ok.down (h : Ok x) (hy : y ≤ x) : Ok y :=
  ExpOK.of_le h (mul_le_mul_of_nonneg_right hy log_two_pos.le)

theorem Ok.next (h : Ok x) : Ok (x+1) := by
  rw [Ok, add_mul, one_mul]
  exact ExpOK.add h (.log _)

theorem dy_next (h : Ok x) : dy (x+1) = dy x * 2 := by
  unfold dy
  rw [add_mul, one_mul, K.exp_add h (.log _), K.exp_log two_pos]

theorem oct_int (n : K) : IntK (oct n) := .floor _

theorem oct_mono (hm : 0 < m) (h : m ≤ n) : oct m ≤ oct n :=
  (oct_int _).le_floor_iff.mpr ((K.floor_le _).trans
    (div_le_div_of_nonneg_right (K.log_le_log hm h) log_two_pos.le))

theorem oct_nonneg (hn : 1 ≤ n) : 0 ≤ oct n :=
  IntK.zero.le_floor_iff.mpr (div_nonneg (by simpa using K.log_le_log one_pos hn)
    log_two_pos.le)

theorem oct_log_le (n : K) : oct n * K.log 2 ≤ n.log :=
  (le_div_iff₀ log_two_pos).mp (K.floor_le _)

theorem ok_oct (n : K) : Ok (oct n) :=
  (.of_le (.log n) (oct_log_le n) : ExpOK _)

theorem dy_oct_le (hn : 0 < n) : dy (oct n) ≤ n :=
  (K.exp_le_iff (ok_oct _) hn).mpr (oct_log_le _)

theorem lt_dy_oct (hn : 0 < n) : n < dy (oct n)*2 := by
  rw [← dy_next (ok_oct _), dy, ← not_le, K.exp_le_iff (ok_oct n).next hn,
    not_le]
  exact (div_lt_iff₀ log_two_pos).mp (K.lt_floor_add_one _)

theorem step_ok (hx : x ∈ (steps n).set) : Ok x :=
  (ok_oct _).down (mem_ticks.mp hx).2.2

theorem dy_ge (hx : x ∈ (steps n).set) : 1 ≤ dy x :=
  dy_zero ▸ dy_mono (step_ok hx) (mem_ticks.mp hx).2.1

theorem dy_le_top (hn : 0 < n) (hx : x ∈ (steps n).set) : dy x ≤ n :=
  (dy_mono (ok_oct _) (mem_ticks.mp hx).2.2).trans (dy_oct_le hn)

theorem ticks_lifts {b : K} (h : Ok b) : LiftsOn dy (ticks b).set :=
  LiftsOn.exp (by zread) (fun _ hx => h.down (mem_ticks.mp hx).2.2)

theorem dy_lifts (n : K) : LiftsOn dy (steps n).set :=
  ticks_lifts (ok_oct _)

/-- A dyadic scale in the list within factor two of m. -/
theorem octave (hm : 1 ≤ m) (h : m ≤ n) :
    ∃ i ∈ (steps n).set, dy i ≤ m ∧ m < dy i * 2 :=
  have hp := one_pos.trans_le hm
  ⟨_, mem_ticks.mpr ⟨oct_int m, oct_nonneg hm, oct_mono hp h⟩, dy_oct_le hp, lt_dy_oct hp⟩

section
variable [IntegrationTheory]

theorem ticks_tele {b : K} (hi : IntK b) (hn : 0 ≤ b) {f : K → K}
    (hf : LiftsOn f (ticks (b+1)).set) :
    (∫ᶻ x, f (x+1) - f x ∂ticks b) = f (b+1) - f 0 := by
  simpa only [add_sub_cancel_right, ticks] using gridBoxZ_telescope IntK.zero (hi.add .one)
    (add_nonneg hn zero_le_one) hf

theorem tele (hn : 1 ≤ n) {f : K → K} (hf : LiftsOn f (ticks (oct n + 1)).set) :
    (∫ᶻ x, f (x+1) - f x ∂steps n) = f (oct n + 1) - f 0 :=
  ticks_tele (oct_int _) (oct_nonneg hn) hf

theorem dy_sum (hn : 1 ≤ n) : integralZ (steps n) dy ≤ n * 2 := by
  calc
    _ = dy (oct n + 1) - dy 0 := by
      rw [← tele hn (ticks_lifts (ok_oct n).next)]
      zmerge (steps n)
      intro x hx; rw [dy_next (step_ok hx)]; karith
    _ ≤ _ := by
      rw [dy_next (ok_oct _), dy_zero]
      exact (sub_le_self _ zero_le_one).trans
        (mul_le_mul_of_nonneg_right (dy_oct_le (one_pos.trans_le hn)) two_pos.le)

theorem dy_inv_sum (hn : 1 ≤ n) : (∫ᶻ x, (dy x)⁻¹ ∂steps n) ≤ 2 := by
  have pos {x} (hx : 0 ≤ x) (hy : x ≤ oct n + 1) : 0 < dy x :=
    one_pos.trans_le (dy_zero ▸ dy_mono ((ok_oct n).next.down hy) hx)
  let f x := -(dy x)⁻¹ * 2
  have l : LiftsOn f (ticks (oct n + 1)).set :=
    (((ticks_lifts (ok_oct n).next).inv fun _ hx => (pos (mem_ticks.mp hx).2.1
      (mem_ticks.mp hx).2.2).ne').neg).mul (.const _)
  calc
    _ = f (oct n + 1) - f 0 := by
      rw [← tele hn l]
      zmerge (steps n)
      intro x hx; unfold f; rw [dy_next (step_ok hx), mul_inv]
      karith
    _ ≤ _ := by
      unfold f
      rw [dy_zero, inv_one, neg_one_mul, sub_neg_eq_add]
      have h := inv_pos.mpr (pos (add_nonneg (oct_nonneg hn) zero_le_one) le_rfl)
      karith [h]

omit [IntegrationTheory] in
theorem half_le_log : 1/2 ≤ K.log 2 := by
  have h := K.add_one_le_exp (.log ((2:K)⁻¹))
  rw [K.exp_log (inv_pos.mpr two_pos), K.log_inv] at h
  karith [h]

theorem steps_mass (hn : 1 ≤ n) (hp : Price (-1.25) n) : (steps n).mass ≤ 5 * K.logSize := by
  have h := oct_nonneg hn
  unfold steps ticks
  rw [grid_mass IntK.zero (oct_int _) (add_nonneg h zero_le_one), sub_zero]
  have l := K.log_le_log (one_pos.trans_le hn) (show n ≤ mon (-2) by zprice +sign [hp])
  rw [K.log_mon, map_neg, map_ofNat] at l
  karith [l, h * half_le_log, oct_log_le n, one_lt_log]

end

/-! ## Shells

For n ≥ 1 we estimate the concentrative averages on shells given
by q ≍ 1 + n sin θ, where θ is the angle between a testing direction
and a mesh normal. The coarsely dyadic shell grid runs over u=2^i from
1 through n^(1/8), with q=u^8. This allows summable estimates with a
factor δ=(q/n)^(1/8) + (1/q)^(1/8).
-/

def root (x : K) := K.sqrt (K.sqrt (K.sqrt x))

theorem root_nn (x : K) : 0 ≤ root x := K.sqrt_nonneg _

theorem root_pow (hx : 0 ≤ x) : root x^8 = x := by
  rw [show 8 = 2*2*2 from rfl, pow_mul, pow_mul, root,
    K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt hx]

theorem pow_root (hx : 0 ≤ x) : root (x^8) = x :=
  pow_left_inj₀ (root_nn _) hx (show 8 ≠ 0 by decide) |>.mp (root_pow (pow_nonneg hx _))

theorem root_mono (hx : 0 ≤ x) (hy : x ≤ y) : root x ≤ root y := by
  rw [← pow_le_pow_iff_left₀ (root_nn _) (root_nn _) (show 8 ≠ 0 by decide),
    root_pow hx, root_pow (hx.trans hy)]
  exact hy

theorem root_one : root 1 = 1 := by simpa using pow_root (show 0 ≤ (1:K) by exact zero_le_one)

theorem root_ge (hn : 1 ≤ n) : 1 ≤ root n :=
  root_one ▸ root_mono zero_le_one hn

theorem root_le (hn : 1 ≤ n) : root n ≤ n := by
  calc
    _ ≤ root n ^ 8 := le_self_pow₀ (root_ge hn) (by decide)
    _ = n := root_pow (zero_le_one.trans hn)

abbrev shells (n : K) := steps (root n)

def radius (n i : K) := dy (min (max 0 i) (oct (root n))) ^ 8

def slack (n q : K) := root q / root n + (root q)⁻¹

/-- Shell window weight for cosine b. -/
def window (n q b : K) :=
  let r := max 1 (n * span b)
  max 0 (min 1 (min (2*r-q) (257*q-r)))

variable {q b i : K}

theorem lifts_radius (n : K) : Lifts (radius n) := by
  unfold radius dy; zread
  exact fun _ _ => (ok_oct _).down (min_le_right ..)

structure Scale (n : K) : Prop where
  one : 1 ≤ n
  price : Price (-1.25) n

theorem Scale.pos (h : Scale n) : 0 < n := one_pos.trans_le h.one

structure Shell (n q : K) : Prop extends Scale n where
  q1 : 1 ≤ q
  qn : q ≤ n

theorem Shell.qpos (h : Shell n q) : 0 < q := one_pos.trans_le h.q1

theorem Shell.slack_pos (h : Shell n q) : 0 < slack n q := by
  have := one_pos.trans_le (root_ge h.q1)
  have := one_pos.trans_le (root_ge h.one)
  unfold slack; positivity

theorem radius_spec (h : Scale n) (i : K) : Shell n (radius n i) := by
  let t := min (max 0 i) (oct (root n))
  have ta : 0 ≤ t := le_min (le_max_left ..) (oct_nonneg (root_ge h.one))
  have tb : t ≤ oct (root n) := min_le_right ..
  have lo : 1 ≤ dy t := dy_zero ▸ dy_mono ((ok_oct _).down tb) ta
  have hi : dy t ≤ root n := (dy_mono (ok_oct _) tb).trans
    (dy_oct_le (one_pos.trans_le (root_ge h.one)))
  exact ⟨h, one_le_pow₀ lo, (pow_le_pow_left₀ (zero_le_one.trans lo) hi _).trans
    (root_pow h.pos.le).le⟩

theorem radius_eq (hi : i ∈ (shells n).set) : radius n i = dy i ^ 8 := by
  obtain ⟨-, hlo, hhi⟩ := mem_ticks.mp hi
  rw [radius, max_eq_right hlo, min_eq_left hhi]

theorem lifts_window (n : K) : Lifts (fun p : K × K => window n p.1 p.2) := by
  unfold window span; zread

theorem window_nn : 0 ≤ window n q b := le_max_left ..

theorem window_le : window n q b ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem window_support (h : window n q b ≠ 0) :
    q ≤ 2 * max 1 (n * span b) ∧ n * span b ≤ 257 * q := by
  have g := lt_of_le_of_ne' window_nn h
  simp only [window, lt_max_iff, lt_irrefl, false_or, lt_min_iff, sub_pos] at g
  exact ⟨g.2.1.le, (le_max_right ..).trans g.2.2.le⟩

theorem window_cover (hn : Scale n) (hb : |b| ≤ 1) :
    ∃ i ∈ (shells n).set, window n (radius n i) b = 1 := by
  let r := max 1 (n * span b)
  have lo : 1 ≤ r := le_max_left ..
  have hi : r ≤ n := max_le hn.one (mul_le_of_le_one_right hn.pos.le
    (le_of_abs_le (span_abs hb)))
  obtain ⟨i, h, H, G⟩ := octave (root_ge lo) (root_mono (zero_le_one.trans lo) hi)
  refine ⟨i, h, window_le.antisymm ?_⟩
  have p : radius n i ≤ r :=
    (radius_eq h).trans_le ((pow_le_pow_left₀ (zero_le_one.trans (dy_ge h)) H _).trans
      (root_pow (zero_le_one.trans lo)).le)
  have t : r ≤ radius n i * 2^8 := by
    rw [radius_eq h, ← mul_pow]
    exact (root_pow (zero_le_one.trans lo)).symm.trans_le (pow_le_pow_left₀ (root_nn _) G.le _)
  refine le_trans (le_min le_rfl (le_min ?_ ?_)) (le_max_right ..)
  · karith [lo, p]
  · karith [t, (radius_spec hn i).q1]

theorem slack_lifts (hn : Scale n) : Lifts (fun i => slack n (radius n i)) := by
  have hp (x) (h : 1 ≤ x) := (one_pos.trans_le (root_ge h)).ne'
  have l : Lifts root := by unfold root; zread
  unfold slack
  zread [l, lifts_radius n]
  · exact hp _ hn.one
  · exact fun i _ => hp _ (radius_spec hn i).q1

theorem slack_sum [IntegrationTheory] (hn : Scale n) :
    (∫ᶻ i, slack n (radius n i) ∂shells n) ≤ 4 := by
  calc
    _ = integralZ (shells n) dy / root n + (∫ᶻ i, (dy i)⁻¹ ∂shells n) := by
      zmerge (shells n)
      intro i h; rw [slack, radius_eq h, pow_root (zero_le_one.trans (dy_ge h))]
    _ ≤ 2 + 2 := by
      have lo := root_ge hn.one
      exact add_le_add ((div_le_iff₀' (one_pos.trans_le lo)).mpr (dy_sum lo)) (dy_inv_sum lo)
    _ = 4 := by karith

theorem shells_mass [IntegrationTheory] (hn : Scale n) :
    (shells n).mass ≤ 5 * K.logSize :=
  steps_mass (root_ge hn.one) (hn.price.of_abs_le (by
    rw [abs_of_pos hn.pos, abs_of_nonneg (root_nn n)]
    exact root_le hn.one))

/-- Hints for order-of-magnitude arithmetic within a shell. -/
theorem Shell.bounds (h : Shell n q) : 1 ≤ q ∧ q ≤ n :=
  ⟨h.q1, h.qn⟩

theorem Shell.slack_geo (h : Shell n q) :
    0 < slack n q ∧ slack n q ≤ 8 ∧ q/n ≤ slack n q ^ 8 ∧ q⁻¹ ≤ slack n q ^ 8 ∧
      (root q)⁻¹ ≤ slack n q := by
  refine ⟨h.slack_pos, ?_, ?_, ?_, ?_⟩ <;> unfold slack root <;> ktropic [h.bounds]

theorem root_hints (hx : 0 ≤ x) : 0 ≤ root x ∧ root x^8 = x :=
  ⟨root_nn _, root_pow hx⟩

/-! ## Latitude counting

For a given pitch, the window measures proximity (at scale q/n)
of the spinning normal m to the tested axis x. Describe its interaction
with the strip E(n·t), where t = x·u for another direction u spinning
at the same speed.
-/

def magnify (n q : K) := n/q / slack n q ^ 4

theorem Shell.factor_pos (h : Shell n q) : 0 < n/q :=
  div_pos h.pos h.qpos

theorem Shell.factor_price (h : Shell n q) : Price (-1.25) (n/q) := by
  zprice +sign [h.q1, h.price]

theorem Shell.mag_pos (h : Shell n q) : 0 < magnify n q :=
  div_pos h.factor_pos (pow_pos h.slack_pos _)

theorem Shell.mag_price (h : Shell n q) : Price (-3) (magnify n q) := by
  unfold magnify
  zprice +sign [h.q1, h.pos, h.price, h.slack_geo.2.2.1, h.slack_pos]

theorem edge_sq (hb : |b| ≤ 1) : abs (|b|-1) ≤ span b ^ 2 := by
  rw [span_sq hb, ← sq_abs, abs_of_nonpos (sub_nonpos.mpr hb)]
  karith [abs_nonneg b * hb]

private theorem curvature (x m : KS2) (hc : |height m| ≤ 7/10) :
    3/10 ≤ |accel x m| + span (dp x m)^2 := by
  have g : |height x * height m| ≤ 7/10 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (height_abs x)).trans hc
  have b := abs_sub (height x * height m) (accel x m)
  rw [show height x * height m - accel x m = dp x m from sub_sub_cancel _ _] at b
  karith [g, b, (neg_le_abs _).trans (edge_sq (dp_abs x m))]

private theorem curvature_window (h : Shell n q) (x m : KS2) (hc : |height m| ≤ 7/10) :
    window n q (dp x m) ≤ c 10 *
      (1/(n/q) + accel x m ^ 2 * E (n/q * drift x m)) := by
  rw [← sq_abs, E, abs_mul, abs_of_pos h.factor_pos]
  by_cases hz : window n q (dp x m) = 0
  · rw [hz]
    ktropic [h.bounds]
  · ktropic [@window_le _ _ _ n q (dp x m), (window_support hz).2, h.bounds,
      curvature x m hc, drift_span x m]

/-- Localize in pitch *more finely* than the shell diameter, or charge
to spin transversality on the strip. -/
private theorem charge (h : Shell n q) (x m u : KS2) :
    window n q (dp x m) * E (n * dp x u) ≤
      c 10 * (1 + n * |dp m u|)^2 *
      (window n q (dp x m) + q * (drift x u ^ 2 * E (n * dp x u))) *
      E (magnify n q * (|height m| - |height x|)) := by
  rw [← sq_abs (drift x u)]
  by_cases hz : window n q (dp x m) = 0
  · rw [hz]; unfold E; ktropic [h.bounds]
  have wp := lt_of_le_of_ne' window_nn hz
  have wu := @window_le _ _ _ n q (dp x m)
  simp only [E, abs_mul, abs_of_pos h.pos, abs_of_pos h.mag_pos,
    abs_sub_comm |height m|]
  unfold magnify
  ktropic [h.bounds, wp, wu, (window_support hz).2, latitude_error x m u,
    span_nn (dp x m), h.slack_geo]

def aperture (n : K) (x : KS2) (q k a : K) :=
  window n q (dp x (normal k a))

def widthAvg (n : K) (x : KS2) (q k : K) :=
  integralZ spinZ (aperture n x q k)

def localizer (n : K) (x : KS2) (q k : K) :=
  E (magnify n q * (pitch k - |height x|))

attribute [local zread] ZMerge.reads_sum Reads.ksph_val

theorem lifts_aperture (n : K) (x : KS2) :
    Lifts (fun p : K × K × K => aperture n x p.1 p.2.1 p.2.2) := by
  unfold aperture; zread [lifts_window n, lifts_dp, lifts_normal]

theorem lifts_accel : Lifts (fun p : KS2 × KS2 => accel p.1 p.2) := by
  unfold accel height; zread [lifts_dp]

theorem lifts_drift : Lifts (fun p : KS2 × KS2 => drift p.1 p.2) := by
  unfold drift; zread

variable {k : K}

theorem pitch_ge_zero (hk : k ∈ pitchZ.set) : 0 ≤ pitch k :=
  (mon_pos _).le.trans (pitch_lb hk)

theorem normal_eq (hk : k ∈ pitchZ.set) (a : K) :
    normal k a = KS2.longitude (spin a + K.pi) (pitch k) :=
  face_eq ⟨pitch_ge_zero hk, (pitch_lt hk).le⟩ _

theorem normal_height (hk : k ∈ pitchZ.set) (a : K) :
    |height (normal k a)| = pitch k := by
  have h := abs_of_nonneg (pitch_ge_zero hk)
  rw [normal_eq hk, height_lon (h.trans_le (pitch_lt hk).le), h]

theorem normal_yaw (k a : K) :
    normal k a = yaw (spin a) (face (pitch k) 0) := by
  rw [face, zero_add, yaw_longitude]; rfl

variable [IntegrationTheory] [GenericTheory]

theorem lifts_widthAvg (n : K) (x : KS2) :
    Lifts (fun p : K × K => widthAvg n x p.1 p.2) := by
  unfold widthAvg; zread [lifts_aperture n x]

theorem widthAvg_nn (n : K) (x : KS2) (q k : K) : 0 ≤ widthAvg n x q k := by
  unfold widthAvg
  zmerge spinZ
  · exact fun _ _ => window_nn
  · zread
  · zread [lifts_aperture n x]

section
variable [ElemTheory]

/-- The horizontal case: concentration of the window alone. -/
theorem widthAvg_le (h : Shell n q) (x : KS2) (hk : k ∈ pitchZ.set)
    (hc : pitch k ≤ 7/10) :
    widthAvg n x q k ≤ c 10.01 / (n/q) := by
  let M a := normal k a
  let T := ∫ᶻ a, accel x (M a) ^ 2 * E (n/q * drift x (M a)) ∂spinZ
  have ht : T ≤ 2 / (n/q) := by
    simp only [T, M, normal_yaw]
    exact (twice_drift x _).spin_concentrate h.factor_pos (by zprice [h.factor_price])
      (fun _ => (abs_neg _).trans_le (drift_abs ..)) (fun _ => accel_abs ..)
  calc
    _ ≤ c 10 * (1/(n/q) + T) := by
      unfold widthAvg T M; zmerge spinZ with spinZ_mass
      · exact fun a _ => curvature_window h x _ ((normal_height hk a).trans_le hc)
      · zread [lifts_aperture n x]
      · zread [lifts_accel, lifts_drift, lifts_normal, lifts_E]
    _ ≤ _ := by ktropic [h.bounds, ht]

theorem strip_le (h : Shell n q) (x u : KS2) (hk : k ∈ pitchZ.set)
    (hc : pitch k ≤ 7/10) {z : K}
    (hz : ∀ a, dp (normal k a) (yaw (spin a) u) = z) :
    (∫ᶻ a, aperture n x q k a * E (n * dp x (yaw (spin a) u)) ∂spinZ) ≤
      c 10.02 * (1 + n * |z|)^2 * localizer n x q k / (n/q) := by
  let T := ∫ᶻ a, drift x (yaw (spin a) u) ^ 2 * E (n * dp x (yaw (spin a) u)) ∂spinZ
  have ht : T ≤ 2/n := (twice_yaw x u).spin_concentrate h.pos (by zprice [h.price])
    (fun _ => accel_abs ..) (fun _ => drift_abs ..)
  calc
    _ ≤ c 10 * (1 + n * |z|)^2 * (widthAvg n x q k + q * T) * localizer n x q k := by
      unfold widthAvg T; zmerge spinZ
      · intro a _
        have g := charge h x (normal k a) (yaw (spin a) u)
        rw [hz, normal_height hk] at g
        exact g
      · zread [lifts_aperture n x, lifts_E, lifts_dp, lifts_yaw, lifts_spin]
      · zread [lifts_aperture n x, lifts_drift, lifts_E, lifts_dp, lifts_yaw, lifts_spin]
    _ ≤ _ := by
      have p : 0 < localizer n x q k := E_pos _
      ktropic [p, ht, h.bounds, widthAvg_le h x hk hc]

end

theorem localizer_avg (h : Shell n q) (x : KS2) :
    integralZ pitchZ (localizer n x q) ≤ 3 / magnify n q :=
  pitch_concentrate h.mag_pos h.mag_price _

omit [IntegrationTheory] [GenericTheory] in
private theorem cap_window (h : Shell n q) (hb : |b| ≤ 1) :
    window n q b ≤ c 10 * cap ((n/q)^2) b := by
  by_cases hz : window n q b = 0
  · rw [hz]; ktropic [cap_pos ((n/q)^2) b]
  have g := E_le_cap ((n/q)^2) b
  rw [E, abs_mul, abs_of_nonneg (sq_nonneg _)] at g
  ktropic [h.bounds, @window_le _ _ _ n q b, (window_support hz).2,
    span_nn b, edge_sq hb, g]

theorem widthAvg_avg [KS2.Peter] [KBridgeTheory] (h : Shell n q) (x : KS2) :
    integralZ pitchZ (widthAvg n x q) ≤ c 10.01 / (n/q)^2 := by
  calc
    _ ≤ c 10 * nodeAvg (fun k a => cap ((n/q)^2) (dp x (normal k a))) := by
      unfold nodeAvg
      zmerge pitchZ
      · intro k _
        unfold widthAvg
        zmerge spinZ
        · exact fun _ _ => cap_window h (dp_abs ..)
        · zread [lifts_aperture n x]
        · zread [lifts_cap ((n/q)^2), lifts_dp, lifts_normal]
      · zread [lifts_widthAvg n x]
      · zread [lifts_cap ((n/q)^2), lifts_dp, lifts_normal]
    _ ≤ _ := by
      have g := node_cap (sq_pos_of_pos h.factor_pos) (by zprice [h.factor_price]) x
      ktropic [h.bounds, g]

/-! ## Envelopes

The two envelopes (depending on frequency and testing axis)
for the later cloud estimate. One is node-dependent and has
logarithmic cost. The second (for Zygmund data) depends only
on pitch, and has constant cost.
-/

def tube (n : K) (x : KS2) (q k a : K) :=
  (n/q)^2 * aperture n x q k a

def prong (n : K) (x : KS2) (q k : K) :=
  (n/q)^2 * slack n q * widthAvg n x q k +
    (n/q) / slack n q * localizer n x q k

def veilNode (n : K) (x : KS2) (k a : K) :=
  ∫ᶻ i, tube n x (radius n i) k a ∂shells n

def veilPitch (n : K) (x : KS2) (k : K) :=
  ∫ᶻ i, prong n x (radius n i) k ∂shells n

section
omit [IntegrationTheory] [GenericTheory]

theorem aperture_nn (n : K) (x : KS2) (q k a : K) : 0 ≤ aperture n x q k a :=
  window_nn

theorem localizer_pos (n : K) (x : KS2) (q k : K) : 0 < localizer n x q k :=
  E_pos _

theorem tube_nn (n : K) (x : KS2) (q k a : K) : 0 ≤ tube n x q k a :=
  mul_nonneg (sq_nonneg _) (aperture_nn ..)

theorem lifts_tube (hn : Scale n) (x : KS2) :
    Lifts (fun p : K × K × K => tube n x (radius n p.1) p.2.1 p.2.2) := by
  unfold tube
  zread [lifts_radius n, lifts_aperture n x]
  exact fun _ _ => (radius_spec hn _).qpos.ne'

end

omit [GenericTheory] in
theorem cover (hn : Scale n) (x : KS2) (k a : K) :
    1 ≤ (∫ᶻ i, aperture n x (radius n i) k a ∂shells n) := by
  obtain ⟨i, hi, he⟩ := window_cover hn (dp_abs x (normal k a))
  rewrite [← he]
  exact le_gridBoxZ (f := fun i => aperture n x (radius n i) k a)
    (by zread [lifts_aperture n x, lifts_radius n])
    (fun _ _ => aperture_nn ..) hi

theorem prong_nn (h : Shell n q) (x : KS2) (k : K) : 0 ≤ prong n x q k := by
  unfold prong
  ktropic [widthAvg_nn n x q k, localizer_pos n x q k, h.factor_pos, h.slack_pos]

theorem lifts_prong (hn : Scale n) (x : KS2) :
    Lifts (fun p : K × K => prong n x (radius n p.1) p.2) := by
  unfold prong localizer magnify
  zread [slack_lifts hn, lifts_radius n, lifts_widthAvg n x, lifts_pitch, lifts_E]
  · exact fun _ _ => (radius_spec hn _).qpos.ne'
  · exact fun _ _ => (radius_spec hn _).slack_pos.ne'
  · exact fun _ _ => pow_ne_zero _ (radius_spec hn _).slack_pos.ne'

theorem lifts_veilNode (hn : Scale n) (x : KS2) :
    Lifts (fun p : K × K => veilNode n x p.1 p.2) := by
  unfold veilNode; zread [lifts_tube hn x]

theorem lifts_veilPitch (hn : Scale n) (x : KS2) : Lifts (veilPitch n x) := by
  unfold veilPitch; zread [lifts_prong hn x]

theorem veilNode_nn (hn : Scale n) (x : KS2) (k a : K) : 0 ≤ veilNode n x k a := by
  unfold veilNode; zmerge (shells n)
  · exact fun _ _ => tube_nn ..
  · zread
  · zread [lifts_tube hn x]

theorem veilPitch_nn (hn : Scale n) (x : KS2) (k : K) : 0 ≤ veilPitch n x k := by
  unfold veilPitch; zmerge (shells n)
  · exact fun _ _ => prong_nn (radius_spec hn _) ..
  · zread
  · zread [lifts_prong hn x]

variable [KS2.Peter] [KBridgeTheory]

theorem tube_avg (h : Shell n q) (x : KS2) :
    nodeAvg (tube n x q) ≤ c 10.02 := by
  calc
    _ = (n/q)^2 * integralZ pitchZ (widthAvg n x q) := by
      unfold nodeAvg
      zmerge pitchZ; intro k _
      unfold widthAvg
      zmerge spinZ; exact fun _ _ => rfl
    _ ≤ _ := by ktropic [h.bounds, widthAvg_avg h x]

theorem prong_avg (h : Shell n q) (x : KS2) :
    integralZ pitchZ (prong n x q) ≤ c 10.02 * slack n q := by
  calc
    _ = (n/q)^2 * slack n q * integralZ pitchZ (widthAvg n x q) +
      (n/q) / slack n q * integralZ pitchZ (localizer n x q) := by
      zmerge pitchZ; exact fun _ _ => rfl
    _ ≤ _ := by
      have a := localizer_avg h x
      unfold magnify at a
      ktropic [h.bounds, h.slack_geo, widthAvg_avg h x, a]

theorem veilNode_avg (hn : Scale n) (x : KS2) :
    nodeAvg (veilNode n x) ≤ c 10.03 * K.logSize := by
  have l := lifts_tube hn x
  calc
    _ = ∫ᶻ i, nodeAvg (tube n x (radius n i)) ∂shells n := by
      unfold nodeAvg veilNode
      conv => rhs; rw [swap (by zread [l])]
      zmerge pitchZ
      intro k _
      exact swap (by zread [l])
    _ ≤ c 10.02 * (shells n).mass := by
      zmerge (shells n)
      · intro i _; rw [mul_one]; exact tube_avg (radius_spec hn _) _
      · unfold nodeAvg; zread [l]
      · zread
    _ ≤ _ := by ktropic [shells_mass hn, one_lt_log]

theorem veilPitch_avg (hn : Scale n) (x : KS2) :
    integralZ pitchZ (veilPitch n x) ≤ c 10.03 := by
  unfold veilPitch
  rw [swap (by zread [lifts_prong hn x])]
  calc
    _ ≤ c 10.02 * (∫ᶻ i, slack n (radius n i) ∂shells n) := by
      zmerge (shells n)
      · exact fun _ _ => prong_avg (radius_spec hn _) x
      · zread [lifts_prong hn x]
      · zread [slack_lifts hn]
    _ ≤ _ := by ktropic [slack_sum hn]

end

/-! ## Longitude concentration

On a given window, estimate time spent near the strip. Use the
same FTC trick both where the velocity is large and where it's
small (then test acceleration against a weight on velocity).
-/

def phase (n : K) (y : KS2) (z φ : K) := n * dp y (KS2.longitude φ z)

def velocity (n : K) (y : KS2) (z φ : K) := n * drift y (KS2.longitude φ z)

def bend (n : K) (y : KS2) (z φ : K) := n * accel y (KS2.longitude φ z)

def spread (n : K) (y : KS2) := n * span (height y)

/-- Eighth root of the latitude loss. -/
def bonus (n z : K) := root (1 + n * |z|)

attribute [local zread] Reads.longitude

theorem lifts_phase (n : K) :
    Lifts (fun p : KS2 × K × K => phase n p.1 p.2.1 p.2.2) := by
  unfold phase; zread [lifts_dp]

theorem twice_phase [ElemTheory] (n : K) (y : KS2) (z : K) :
    Twice (phase n y z) (velocity n y z) (bend n y z) :=
  (twice_lon y z).cmul n

theorem twice_velocity [ElemTheory] (n : K) (y : KS2) (z : K) :
    Twice (velocity n y z) (bend n y z) (fun φ => -velocity n y z φ) := by
  unfold velocity bend
  simpa only [mul_neg] using (twice_lon_drift y z).cmul n

variable {n z q : K} {y : KS2}

theorem bonus_bounds (hn : Scale n) (z : K) :
    1 ≤ bonus n z ∧ bonus n z ^ 8 = 1 + n * |z| :=
  have h : 1 ≤ 1 + n * |z| := le_add_of_nonneg_right (mul_nonneg hn.pos.le (abs_nonneg _))
  ⟨root_ge h, root_pow (zero_le_one.trans h)⟩

theorem bonus_zero (n : K) : bonus n 0 = 1 := by simp [bonus, root_one]

theorem phase_abs (hn : Scale n) (y : KS2) (z φ : K) : |phase n y z φ| ≤ n := by
  rw [phase, abs_mul, abs_of_pos hn.pos]
  exact mul_le_of_le_one_right hn.pos.le (dp_abs ..)

theorem spread_bounds (hn : Scale n) (y : KS2) : 0 ≤ spread n y ∧ spread n y ≤ n :=
  ⟨mul_nonneg hn.pos.le (span_nn _),
    mul_le_of_le_one_right hn.pos.le (le_of_abs_le (span_abs (height_abs _)))⟩

theorem phase_energy (hz : |z| ≤ 1) (n : K) (y : KS2) (φ : K) :
    velocity n y z φ ^ 2 + bend n y z φ ^ 2 =
      spread n y ^ 2 * span z ^ 2 := by
  rw [velocity, bend, mul_pow, mul_pow, ← mul_add, energy, height_lon hz, spread,
    mul_pow, mul_assoc]

theorem bend_le (hn : Scale n) (hz : |z| ≤ 1) (y : KS2) (φ : K) :
    |bend n y z φ| ≤ n * |z| + |phase n y z φ| := by
  rw [bend, accel, height_lon hz, mul_sub]
  refine (abs_sub ..).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_pos hn.pos, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (height_abs _)) hn.pos.le

structure Active (n q : K) (y : KS2) (z : K) : Prop extends Shell n q where
  on : window n q (height y) ≠ 0
  zhalf : |z| ≤ 1/2

namespace Active

theorem zero (h : Active n q y z) : Active n q y 0 :=
  ⟨h.toShell, h.on, by norm_num⟩

theorem zone (h : Active n q y z) : |z| ≤ 1 := h.zhalf.trans (by karith)

theorem spread_geo (h : Active n q y z) :
    q ≤ 2 * max 1 (spread n y) ∧ spread n y ≤ 257 * q :=
  window_support h.on

private theorem kinematics (h : Active n q y z) (φ : K) :
    |velocity n y z φ| ^ 2 + |bend n y z φ| ^ 2 = spread n y ^ 2 * span z ^ 2 ∧
      0 ≤ span z ∧ 1/2 ≤ span z ^ 2 ∧ span z ≤ 1 := by
  refine ⟨?_, span_nn _, ?_, le_of_abs_le (span_abs h.zone)⟩
  · rw [sq_abs, sq_abs, phase_energy h.zone]
  · rw [span_sq h.zone, ← sq_abs]
    karith [h.zhalf, abs_nonneg z * h.zhalf]

theorem bend_bound (h : Active n q y z) (φ : K) : |Forge.bend n y z φ| ≤ 1024 * q := by
  ktropic [h.kinematics φ, h.spread_geo.2, spread_bounds h.toScale y, h.bounds]

private theorem velocity_bound (h : Active n q y z) (φ : K) :
    |-velocity n y z φ| ≤ 1024 * q := by
  rw [abs_neg]
  ktropic [h.kinematics φ, h.spread_geo.2, spread_bounds h.toScale y, h.bounds]

private theorem collision (h : Active n q y z) (φ : K) :
    E (phase n y z φ) ≤ c 10 * bonus n z ^ 6 / q *
      (1 + velocity n y z φ ^ 2 * E (phase n y z φ) / q +
       bend n y z φ ^ 2 * E (((root q)^6)⁻¹ * velocity n y z φ) / root q ^ 14) := by
  rw [← sq_abs, ← sq_abs (bend ..)]
  unfold E
  have p : 0 < ((root q)^6)⁻¹ :=
    inv_pos.mpr (pow_pos (one_pos.trans_le (root_ge h.q1)) _)
  rw [abs_mul, abs_of_pos p]
  ktropic [h.bounds, bonus_bounds h.toScale z, root_hints h.qpos.le, h.kinematics φ,
    h.spread_geo.1, spread_bounds h.toScale y, bend_le h.toScale h.zone y φ]

theorem concentrate [ElemTheory] [IntegrationTheory] [GenericTheory] (h : Active n q y z) :
    (∫ᶻ φ, E (phase n y z φ) ∂circle) ≤ c 10.01 * bonus n z ^ 6 / q := by
  let p := ((root q)^6)⁻¹
  let S := ∫ᶻ φ, velocity n y z φ ^ 2 * E (phase n y z φ) ∂circle
  let T := ∫ᶻ φ, bend n y z φ ^ 2 * E (p * velocity n y z φ) ∂circle
  have t := twice_phase n y z
  calc
    _ ≤ c 10 * bonus n z ^ 6 / q * (1 + S/q + T/root q^14) := by
      unfold S T
      zmerge circle with circle_mass
      · exact fun _ _ => collision h _
      · zread [lifts_E, t.pair.val]
      · zread [lifts_E, t.pair.val, t.pair.dif, t.next.dif]
        · exact h.qpos.ne'
        · exact pow_ne_zero _ (one_pos.trans_le (root_ge h.q1)).ne'
    _ ≤ _ := by
      have hs : S ≤ 1024 * q := t.collision h.bend_bound
      have hp : 0 < p := inv_pos.mpr (pow_pos (one_pos.trans_le (root_ge h.q1)) _)
      have ht : T ≤ (1024 * q) / ((root q)^6)⁻¹ :=
        (twice_velocity ..).concentrate hp h.velocity_bound
      ktropic [hs, ht, h.bounds, root_hints h.qpos.le, (bonus_bounds h.toScale z).1]

end Active

end

/-!
# Cloud estimate

Internal proof for angular synthesis (ADS `isynth`).
Bound the inverse Funk packet pairing with longitude data.

* Write a localized packet, with two vanishing moments, as
  second derivative of another localized function.
* On a longitude circle and within a shell, we have an approximate
  such formula again, with appropriate scaling. Also for the
  difference with the equatorial kernel.
* Integrate by parts against triangle-smoothed data. For Lipschitz
  data, this gives a good bound in the shell. For Zygmund data,
  averaging over spin with aligned data, we get an extra gain
  (necessary for summability).
* Use this for data given on a latitude band; can allow power tails.
  The main bounds are `Packet.assay_lip`, `Packet.assay_trace`, and
  `Packet.assay_diff`; the envelopes and their bounds are above.
-/

open ZoomCalc

attribute [local zread] ZMerge.reads_sum

variable [Request] [Design] [Block]

structure Packet (n D : K) (F : K → K) : Prop extends Scale n where
  lifts : Lifts F
  even (x) : F (-x) = F x
  mean : prim (-n) F n = 0
  nn : 0 ≤ D
  val {x} : |x| ≤ n → |F x| ≤ D * E x ^ 4
  diff {x y} : |x| ≤ n → |y| ≤ n → |x-y| ≤ 2 →
    |F x - F y| ≤ D * E x ^ 4 * |x-y|

def tailOne (n : K) := prim (-n)
def tailTwo (n : K) (F : K → K) := prim (-n) (tailOne n F)

variable {n D : K} {F : K → K}

section
variable [IntegrationTheory]

namespace Packet

theorem pair₁ (h : Packet n D F) : Pair (tailOne n F) F :=
  pair_prim h.lifts _

theorem pair₂ (h : Packet n D F) : Pair (tailTwo n F) (tailOne n F) :=
  pair_prim h.pair₁.val _

theorem odd (h : Packet n D F) (x : K) :
    tailOne n F (-x) = -(tailOne n F x) := by
  have hz : tailOne n F n = 0 := h.mean
  calc
    _ = integralZ (boxZ x n) F := by
      have g := box_flip h.lifts (-n) (-x)
      simp only [h.even, neg_neg] at g
      exact g
    _ = _ := by rw [h.pair₁.ftc, hz, zero_sub]

theorem twice_mean (h : Packet n D F) : tailTwo n F n = 0 := by
  have g := box_flip h.pair₁.val (-n) n
  simp only [h.odd, neg_neg, integralZ_neg] at g
  exact neg_eq_self.mp g

end Packet

variable [GenericTheory] {x y B : K}

private theorem tail_abs (hf : Lifts F) (hz : tailOne n F n = 0) (hx : |x| ≤ n)
    (hB : 0 ≤ B) (h : ∀ t, |t| ≤ n → |x| ≤ |t| → |F t| ≤ B * E t) :
    |tailOne n F x| ≤ B * 2 := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  have aux (a b : K) (hab : a ≤ b) (la : -n ≤ a) (rb : b ≤ n)
      (g : ∀ t, a ≤ t → t ≤ b → |x| ≤ |t|) :
      |integralZ (boxZ a b) F| ≤ B * 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (box_E a b) hB)
    have := box_pos hab
    zmerge (boxZ a b)
    · intro t ht; rw [boxZ_set_k, Set.uIcc_of_le hab] at ht
      exact h _ (abs_le.mpr ⟨la.trans ht.1, ht.2.trans rb⟩) (g _ ht.1 ht.2)
    · zread [hf]
    · zread [lifts_E]
  rcases le_total x 0 with p|p
  · exact aux _ _ l le_rfl r (fun t _ b => (abs_of_nonpos p).trans_le
      ((neg_le_neg b).trans (neg_le_abs t)))
  · have g : Pair (tailOne n F) F := pair_prim hf _
    have v := aux _ _ r l le_rfl (fun t a _ => (abs_of_nonneg p).trans_le
      (a.trans (le_abs_self t)))
    rwa [g.ftc, hz, zero_sub, abs_neg] at v

theorem Pair.diff_bound {f : K → K} (hf : Pair f F)
    (h : ∀ t ∈ Set.uIcc x y, |F t| ≤ B) :
    |f x - f y| ≤ B * |x-y| := by
  have aux (a b : K) (hab : a ≤ b) (he : Set.uIcc a b = Set.uIcc x y) :
      |f b - f a| ≤ B * |b-a| := by
    have := box_pos hab
    rw [← hf.ftc, abs_of_nonneg (sub_nonneg.mpr hab), ← boxZ_mass_k]
    zmerge (boxZ a b)
    · intro t ht; rw [boxZ_set_k, he] at ht; rw [mul_one]; exact h t ht
    · zread [hf.dif]
    · zread
  rcases le_total y x with p|p
  · exact aux _ _ p (Set.uIcc_comm _ _)
  · rw [abs_sub_comm, abs_sub_comm x]
    exact aux _ _ p rfl

omit [IntegrationTheory] [GenericTheory] in
private theorem near_abs (hx : |x| ≤ n) (hy : |y| ≤ n) (d : |x-y| ≤ 2)
    {t} (ht : t ∈ Set.uIcc x y) : |t| ≤ n ∧ |x| ≤ |t| + 2 := by
  have a := abs_le.mp hx; have b := abs_le.mp hy
  refine ⟨abs_le.mpr ⟨(le_min a.1 b.1).trans ht.1, ht.2.trans (max_le a.2 b.2)⟩, ?_⟩
  have p := abs_sub t (t-x)
  rw [sub_sub_cancel] at p
  exact p.trans (add_le_add_right ((Set.abs_sub_left_of_mem_uIcc ht).trans
    ((abs_sub_comm y x).trans_le d)) _)

namespace Packet

theorem first (h : Packet n D F) (hx : |x| ≤ n) :
    |tailOne n F x| ≤ c 10 * D * E x ^ 2 := by
  rw [← div_mul_cancel₀ (_ * E x ^ 2) (show (2:K) ≠ 0 from two_ne_zero)]
  apply tail_abs h.lifts h.mean hx (by ktropic [h.nn, E_pos x])
  intro t ht p
  refine (h.val ht).trans ?_
  unfold E
  ktropic [p, h.nn]

theorem first_diff (h : Packet n D F) (hx : |x| ≤ n) (hy : |y| ≤ n)
    (d : |x-y| ≤ 2) :
    |tailOne n F x - tailOne n F y| ≤ c 10 * D * E x ^ 2 * |x-y| := by
  apply h.pair₁.diff_bound
  intro t ht
  obtain ⟨g, p⟩ := near_abs hx hy d ht
  refine (h.val g).trans ?_
  unfold E
  ktropic [p, h.nn]

theorem second (h : Packet n D F) (hx : |x| ≤ n) :
    |tailTwo n F x| ≤ c 10.01 * D * E x := by
  rw [← div_mul_cancel₀ (_ * E x) (show (2:K) ≠ 0 from two_ne_zero)]
  apply tail_abs h.pair₁.val h.twice_mean hx (by ktropic [h.nn, E_pos x])
  intro t ht p
  refine (h.first ht).trans ?_
  unfold E
  ktropic [p, h.nn]

theorem second_diff (h : Packet n D F) (hx : |x| ≤ n) (hy : |y| ≤ n)
    (d : |x-y| ≤ 2) :
    |tailTwo n F x - tailTwo n F y| ≤ c 10.01 * D * E x * |x-y| := by
  apply h.pair₂.diff_bound
  intro t ht
  obtain ⟨g, p⟩ := near_abs hx hy d ht
  refine (h.first g).trans ?_
  unfold E
  ktropic [p, h.nn]

end Packet
end

/-! ## Ironing

Prepare the integration by parts. The denominator is
`1 + (n·sin θ)^2`, comparable to `q^2` on the shell.
-/

def denom (n : K) (y : KS2) := 1 + spread n y ^ 2

def strip (n : K) (y : KS2) (z φ : K) := E (phase n y z φ)

def blade (F : K → K) (n z : K) (y : KS2) (φ : K) := F (phase n y z φ)

/-- A family of longitude kernels, indexed by y. -/
structure Iron (n D z : K) (g : KS2 → K → K) : Prop extends Scale n where
  nn : 0 ≤ D
  half : |z| ≤ 1/2
  lifts : Lifts (fun p : KS2 × K => g p.1 p.2)
  ready {y q} : Active n q y z → ∃ H H' H'', Twice H H' H'' ∧
    ∀ φ, |g y φ| ≤ D * strip n y z φ ∧
         |H φ| ≤ D * strip n y z φ ∧
         |denom n y * g y φ - H'' φ| ≤
          D * bonus n z ^ 9 * root q ^ 7 * strip n y z φ

variable {z q φ : K} {y : KS2}

theorem Active.cost (h : Active n q y z) : 1 ≤ denom n y ∧
    denom n y ≤ c 10 * q^2 ∧ q^2 ≤ c 10 * denom n y := by
  unfold denom
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_, ?_⟩ <;>
    ktropic [h.spread_geo, h.q1, (spread_bounds h.toScale y).1]

theorem lifts_strip (n : K) :
    Lifts (fun p : KS2 × K × K => strip n p.1 p.2.1 p.2.2) := by
  unfold strip; zread [lifts_E, lifts_phase n]

theorem strip_pos (n : K) (y : KS2) (z φ : K) : 0 < strip n y z φ := E_pos _

theorem Packet.lifts_blade (h : Packet n D F) :
    Lifts (fun p : K × KS2 × K => blade F n p.1 p.2.1 p.2.2) := by
  unfold blade; zread [h.lifts, lifts_phase n]

private def rem (n : K) (y : KS2) (z φ : K) :=
  1 + bend n y z φ ^ 2 + (spread n y * z)^2

private def err (F : K → K) (n z : K) (y : KS2) (φ : K) :=
  rem n y z φ * blade F n z y φ - bend n y z φ * blade (tailOne n F) n z y φ

private theorem rem_eq (h : Active n q y z) (φ : K) :
    rem n y z φ = denom n y - velocity n y z φ ^ 2 := by
  have e := phase_energy h.zone n y φ
  rw [span_sq h.zone] at e
  unfold rem denom
  karith [e]

private theorem phase_sub (h : Active n q y z) (φ : K) :
    |phase n y z φ - phase n y 0 φ| ≤ 2 * (n * |z|) := by
  rw [phase, phase, ← mul_sub, abs_mul, abs_of_pos h.pos, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dp_lon_sub y h.zone _) h.pos.le

private theorem abs_right (x y : K) : |y| ≤ |x| + |x-y| :=
  by simpa only [sub_sub_cancel] using abs_sub x (x-y)

theorem abs_mul_diff (a a' b b' : K) : |a*b - a'*b'| ≤
    |a-a'| * |b| + (|a| + |a-a'|) * |b-b'| := by
  rw [show a*b - a'*b' = (a-a')*b + a'*(b-b') by karith]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_right ..) (abs_nonneg _))

private theorem coeff (h : Active n q y z) (φ : K) :
    (|rem n y z φ| + |bend n y z φ|) * E (phase n y z φ) ≤
      c 10 * bonus n z ^ 9 * root q ^ 7 := by
  rw [rem, abs_of_nonneg (by positivity), ← sq_abs, mul_pow, ← sq_abs z, E]
  ktropic [h.bend_bound φ, bend_le h.toScale h.zone y φ, h.bounds, h.zone,
    h.spread_geo.2, spread_bounds h.toScale y,
    root_hints h.qpos.le, bonus_bounds h.toScale z]

private theorem coeff_diff (h : Active n q y z) (φ : K) (d : n * |z| ≤ 1) :
    (|rem n y z φ - rem n y 0 φ| + |bend n y z φ - bend n y 0 φ|) *
      E (phase n y z φ) ≤ c 10 * (n * |z|) := by
  have db : |bend n y z φ - bend n y 0 φ| ≤ n * |z| := by
    rw [bend, bend, ← mul_sub, abs_mul, abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_left (accel_lon_sub y h.zone _) h.pos.le
  let b := bend n y z φ
  let a := bend n y 0 φ
  have dr : |rem n y z φ - rem n y 0 φ| ≤
      (|b-a| * |b| + (|b| + |b-a|) * |b-a|) + spread n y ^ 2 * |z|^2 := by
    rw [show rem n y z φ - rem n y 0 φ = (b*b - a*a) + (spread n y * z)^2 by
      unfold rem b a; karith]
    refine (abs_add_le ..).trans (add_le_add (abs_mul_diff ..) ?_)
    rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_abs]
  unfold b a at dr
  unfold E
  ktropic [db, dr, d, h.pos, bend_le h.toScale h.zone y φ, spread_bounds h.toScale y]

theorem E_bounds (x : K) : 0 < E x ∧ E x ≤ 1 := by unfold E; constructor <;> ktropic []

variable [ElemTheory] [IntegrationTheory]

private theorem primitive (h : Packet n D F) (a : Active n q y z) :
    ∃ H' H'', Twice (blade (tailTwo n F) n z y) H' H'' ∧
      ∀ φ, denom n y * blade F n z y φ - H'' φ = err F n z y φ := by
  refine ⟨_, _, (twice_phase ..).compose h.pair₂ h.pair₁, ?_⟩
  intro φ
  rw [err, rem_eq a]
  unfold blade
  karith

variable [GenericTheory]

theorem Packet.iron (h : Packet n D F) (hz : |z| ≤ 1/2) :
    Iron n (c 10.02 * D) z (blade F n z) where
  toScale := h.toScale
  nn := by ktropic [h.nn]
  half := hz
  lifts := by zread [h.lifts_blade]
  ready {y q} a := by
    obtain ⟨_, _, t, r⟩ := primitive h a
    refine ⟨_, _, _, t, ?_⟩
    intro φ
    have p := phase_abs h.toScale y z φ
    have b := E_bounds (phase n y z φ)
    rw [r, err]; unfold blade strip
    refine ⟨?_, ?_, (abs_sub ..).trans ?_⟩
    · ktropic [h.val p, b, h.nn]
    · ktropic [h.second p, b, h.nn]
    · rw [abs_mul, abs_mul]
      ktropic [h.val p, h.first p, h.nn, b, coeff a φ, (bonus_bounds h.toScale z).1, root_ge a.q1]

theorem Packet.iron_diff (h : Packet n D F) (hz : |z| ≤ 1/2) (d : n * |z| ≤ 1) :
    Iron n (c 10.02 * D * (n * |z|)) z (fun y φ => blade F n z y φ - blade F n 0 y φ) where
  toScale := h.toScale
  nn := by ktropic [h.nn, h.pos]
  half := hz
  lifts := by zread [h.lifts_blade]
  ready {y q} a := by
    obtain ⟨_, _, t, r⟩ := primitive h a
    obtain ⟨_, _, t₀, r₀⟩ := primitive h a.zero
    refine ⟨_, _, _, t.sub t₀, ?_⟩
    intro φ
    have p := phase_abs h.toScale y z φ
    have p₀ := phase_abs h.toScale y 0 φ
    have b := E_bounds (phase n y z φ)
    have w := phase_sub a φ
    have e := w.trans (mul_le_of_le_one_right two_pos.le d)
    have u := h.diff p p₀ e
    unfold strip
    refine ⟨?_, ?_, ?_⟩
    · unfold blade
      ktropic [u, b, h.nn, w, h.pos]
    · unfold blade
      ktropic [h.second_diff p p₀ e, b, h.nn, w, h.pos]
    · rw [mul_sub, sub_sub_sub_comm, r, r₀, err, err, sub_sub_sub_comm]
      unfold blade
      refine (abs_sub ..).trans ((add_le_add (abs_mul_diff ..) (abs_mul_diff ..)).trans ?_)
      ktropic [h.val p, h.first p, u, h.first_diff p p₀ e, b, h.nn, w, h.pos,
        coeff a φ, coeff_diff a φ d, d, root_ge a.q1, (bonus_bounds h.toScale z).1]

/-! ## Transfer within a shell -/

open Triangle

def reading (n : K) (g : KS2 → K → K) (f : K → K) (y : KS2) :=
  n^2 * (∫ᶻ φ, g y φ * f φ ∂circle)

namespace Iron

variable {T : K} {f : K → K} {g : KS2 → K → K}

/-- Insert any decomposition majorizing the triangle budget. The
first term, which may use trivial localization, is acceptable at the
indicated size. The rest P (if present) will use latitude counting. -/
theorem transfer (h : Iron n D z g) (a : Active n q y z) (lf : Lifts f)
    (per : ∀ φ, f (φ+τ) = f φ) (bd : ∀ φ, |f φ| ≤ T) {s : K} (hs : slack n q ≤ s)
    {P : K → K} (lp : Lifts P) (pn : ∀ φ, 0 ≤ P φ)
    (dec : ∀ φ, budget q f φ ≤ T * bonus n z^9 * s * q + P φ) :
    |reading n g f y| ≤ c 10.02 * D * (n/q)^2 *
      (T * bonus n z^15 * s + (∫ᶻ φ, strip n y z φ * P φ ∂circle)) := by
  obtain ⟨H, H', H'', j, p⟩ := h.ready a
  obtain ⟨_, t⟩ := twice a.qpos.ne' lf per
  have B := (bonus_bounds h.toScale z).1
  have tn := (abs_nonneg _).trans (bd 0)
  let I := ∫ᶻ φ, strip n y z φ * P φ ∂circle
  let A := T * bonus n z ^ 9 * s * q
  have step : |denom n y * ∫ᶻ φ, g y φ * f φ ∂circle| ≤
      c 10.01 * D * (A * integralZ circle (strip n y z) + I) := by
    have ibp := j.ibp t
    rw [← sub_add_cancel (_ * _) (∫ᶻ φ, H'' φ * smooth q f φ ∂circle)]
    nth_rw 2 [ibp]
    unfold I
    zmerge circle
    · intro φ _
      rw [show denom n y * (g y φ * f φ) - H'' φ * smooth q f φ =
        denom n y * g y φ * (f φ - smooth q f φ) +
        (denom n y * g y φ - H'' φ) * smooth q f φ by karith]
      refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
      simp only [abs_mul, abs_of_pos (one_pos.trans_le a.cost.1), A]
      ktropic [p φ, smooth_le (q := q) lf bd φ, second_le (f := f) (q := q) φ,
        fault_le (f := f) (q := q) φ, dec φ, pn φ, h.nn, tn, B, strip_pos n y z φ,
        a.q1, a.cost, hs, a.slack_geo, root_hints a.qpos.le]
    · zread [lf, h.lifts, j.next.dif, j.pair.val, t.next.dif, t.pair.val]
    · zread [lp, lifts_strip n]
  rw [abs_mul, abs_of_pos (one_pos.trans_le a.cost.1)] at step
  have nn : 0 ≤ I := by
    unfold I; zmerge circle
    · exact fun _ _ => mul_nonneg (strip_pos ..).le (pn _)
    · zread
    · zread [lifts_strip n, lp]
  have cu : integralZ circle (strip n y z) ≤ _ := a.concentrate
  unfold I at *
  unfold A at step
  rw [reading, abs_mul, abs_of_nonneg (sq_nonneg n)]
  ktropic [cu, nn, step, h.nn, tn, B, a.bounds, a.cost, a.slack_pos.trans_le hs]

theorem lip (h : Iron n D z g) (lf : Lifts f) (per : ∀ φ, f (φ+τ) = f φ)
    (u : Lip T f) {x : KS2} {k a : K} (he : height y = dp x (normal k a)) :
    |reading n g f y| ≤ c 10.03 * D * T * bonus n z ^ 15 * veilNode n x k a := by
  obtain ⟨i, hi, w⟩ := window_cover h.toScale (height_abs y)
  let q := radius n i
  have act : Active n q y z :=
    ⟨radius_spec h.toScale i, ne_of_eq_of_ne w one_ne_zero, h.half⟩
  have gain : (n/q)^2 ≤ veilNode n x k a := calc
    _ = tube n x (radius n i) k a := by
      rw [tube, aperture, ← he, w, mul_one]
    _ ≤ _ :=
      le_gridBoxZ (f := fun i => tube n x (radius n i) k a)
        (by zread [lifts_tube h.toScale x]) (fun _ _ => tube_nn ..) hi
  have B := (bonus_bounds h.toScale z).1
  have tn := (abs_nonneg _).trans (u.value 0)
  have dec (φ) : budget q f φ ≤ T * bonus n z ^ 9 * 8 * q + 0 := by
    rw [add_zero]; ktropic [budget_lip act.qpos lf tn u.diff φ, B, tn, act.qpos]
  have e := h.transfer act lf per u.value act.slack_geo.2.1
    (P := fun _ => 0) (by zread) (fun _ => le_rfl) dec
  simp only [mul_zero, integralZ_zero, add_zero] at e
  ktropic [e, gain, act.bounds, h.nn, tn, B]

end Iron

/-! ## Zygmund case

Cancellation and localization in the second term.
-/

/-- Geometry of spinning the body frame. -/
structure Round (x : KS2) (k : K) (Y : K → KS2) : Prop where
  pitchOK : k ∈ pitchZ.set
  lifts : Lifts Y
  axis (a) : height (Y a) = dp x (normal k a)
  sweep (v : KS2) : ∃ u : KS2, ∀ a,
    dp (Y a) v = dp x (yaw (spin a) u) ∧
    dp (normal k a) (yaw (spin a) u) = height v

structure Trace (k T : K) (f : K → K) : Prop extends Zyg T f where
  pos : 0 < T
  lifts : Lifts f
  per (φ : K) : f (φ+τ) = f φ
  polar : vert k ≠ 0 → ∀ φ, f φ = f 0

variable {x : KS2} {k T : K} {Y : K → KS2} {f : K → K}

omit [ElemTheory] in
private theorem polar_budget (t : Trace k T f) (v : vert k ≠ 0)
    (hp : 0 < q) (φ : K) : budget q f φ = 0 := by
  refine le_antisymm ?_ (budget_nonneg φ)
  have d (x h) : |f (x+h) - f x| ≤ 0 * |h| := by
    rw [t.polar v (x+h), t.polar v x, sub_self, abs_zero, zero_mul]
  simpa only [mul_zero] using budget_lip hp t.lifts le_rfl d φ

private theorem Round.sparse (r : Round x k Y) (h : Shell n q)
    (hz : |z| ≤ 1) (v : vert k = 0) (φ : K) :
    (∫ᶻ a, aperture n x q k a * strip n (Y a) z φ ∂spinZ) ≤
      c 10.02 * (1 + n * |z|)^2 * localizer n x q k / (n/q) := by
  have hc : pitch k ≤ 7/10 := by
    rcases pitch_valid r.pitchOK with ⟨g, -⟩|s
    · exact (one_ne_zero (g.symm.trans v)).elim
    · exact s.2.2
  obtain ⟨u, hu⟩ := r.sweep (KS2.longitude φ z)
  simp only [strip, phase, fun a => (hu a).1]
  exact strip_le h x u r.pitchOK hc (fun a => (hu a).2.trans (height_lon hz _))

private theorem Round.mass (r : Round x k Y) (h : Shell n q) (hz : |z| ≤ 1)
    {P : K → K} (lp : Lifts P) (pn : ∀ φ, 0 ≤ P φ)
    (pv : vert k ≠ 0 → ∀ φ, P φ = 0) :
    (∫ᶻ a, aperture n x q k a * (∫ᶻ φ, strip n (Y a) z φ * P φ ∂circle) ∂spinZ) ≤
     (c 10.02 * (1 + n * |z|)^2 * localizer n x q k / (n/q)) * integralZ circle P := by
  calc
    _ = ∫ᶻ φ, (∫ᶻ a, (aperture n x q k a * strip n (Y a) z φ) * P φ ∂spinZ) ∂circle := by
      rw [swap (μ := circle) (by zread [lp, r.lifts, lifts_aperture n x, lifts_strip n])]
      zmerge spinZ; intro _ _
      zmerge circle; exact fun _ _ => (mul_assoc ..).symm
    _ ≤ _ := by
      zmerge circle
      · intro φ _
        rewrite [integralZ_mul_const]
        by_cases v : vert k = 0
        · exact mul_le_mul_of_nonneg_right (r.sparse h hz v φ) (pn φ)
        · rw [pv v φ, mul_zero, mul_zero]
      · zread [lp, r.lifts, lifts_aperture n x, lifts_strip n]
      · zread [lp]

omit [ElemTheory] in
private theorem Trace.threshold (t : Trace k T f) (hq : 1 ≤ q) {b : K} (hb : 0 < b) :
    ∃ P, Lifts P ∧ (∀ φ, 0 ≤ P φ) ∧ (vert k ≠ 0 → ∀ φ, P φ = 0) ∧
      integralZ circle P ≤ 2 * (q * T^2) / b ∧ (∀ φ, budget q f φ ≤ b + P φ) := by
  refine ⟨fun φ => budget q f φ ^ 2 / b, ?_, fun _ => by positivity, ?_, ?_, ?_⟩
  · zread [lifts_budget (q := q) t.lifts]; exact hb.ne'
  · intro v φ
    dsimp only
    rw [polar_budget t v (one_pos.trans_le hq), zero_pow (by decide), zero_div]
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (budget_z hq t.lifts t.toZyg) hb.le)
    exact le_of_eq (by zmerge circle; exact fun _ _ => rfl)
  · intro φ
    dsimp only
    ktropic [hb, budget_nonneg (q := q) (f := f) φ]

namespace Iron

variable {g : KS2 → K → K}

omit [ElemTheory] in
theorem lifts_reading (h : Iron n D z g) (lf : Lifts f) : Lifts (reading n g f) := by
  unfold reading; zread [h.lifts, lf]

private theorem trace_shell (h : Iron n D z g) (t : Trace k T f) (r : Round x k Y)
    (s : Shell n q) :
    (∫ᶻ a, aperture n x q k a * |reading n g f (Y a)| ∂spinZ) ≤
      c 10.03 * D * T * bonus n z ^ 15 * prong n x q k := by
  have b := bonus_bounds h.toScale z
  have hp : 0 < T * bonus n z ^ 9 * slack n q * q := by
    ktropic [t.pos, b.1, s.slack_pos, s.q1]
  obtain ⟨P, lp, pn, pv, pc, dec⟩ := t.threshold s.q1 hp
  let R := T * bonus n z ^ 15 * slack n q
  let G := (c 10.02 : K) * D * (n/q)^2
  calc
    _ ≤ G * (widthAvg n x q k * R + (∫ᶻ a,
        aperture n x q k a * (∫ᶻ φ, strip n (Y a) z φ * P φ ∂circle) ∂spinZ)) := by
      unfold widthAvg; zmerge spinZ
      · intro a _
        rewrite [← mul_add, mul_left_comm G]
        by_cases p : aperture n x q k a = 0
        · rw [p, zero_mul, zero_mul]
        apply mul_le_mul_of_nonneg_left _ (aperture_nn ..)
        apply h.transfer _ t.lifts t.per t.value le_rfl lp pn dec
        exact ⟨s, by rw [r.axis]; exact p, h.half⟩
      · zread [lifts_aperture n x, h.lifts_reading t.lifts, r.lifts]
      · zread [lifts_aperture n x, lifts_strip n, lp, r.lifts]
    _ ≤ _ := by
      have e := r.mass s (h.half.trans (by karith)) lp pn pv
      unfold R G prong
      ktropic [e, pc, t.pos, b, s.bounds, s.slack_pos, widthAvg_nn n x q k, localizer_pos n x q k, h.nn]

theorem trace (h : Iron n D z g) (t : Trace k T f) (r : Round x k Y) :
    (∫ᶻ a, |reading n g f (Y a)| ∂spinZ) ≤
      c 10.03 * D * T * bonus n z ^ 15 * veilPitch n x k := by
  have l := h.lifts_reading t.lifts
  calc
    _ ≤ ∫ᶻ a, (∫ᶻ i,
        aperture n x (radius n i) k a * |reading n g f (Y a)| ∂shells n) ∂spinZ := by
      zmerge spinZ
      · intro a _
        rewrite [integralZ_mul_const]
        exact le_mul_of_one_le_left (abs_nonneg _) (cover h.toScale ..)
      · zread [l, r.lifts]
      · zread [l, r.lifts, lifts_aperture n x, lifts_radius n]
    _ ≤ _ := by
      rewrite [swap (by zread [l, r.lifts, lifts_aperture n x, lifts_radius n])]
      unfold veilPitch; zmerge (shells n)
      · exact fun _ _ => h.trace_shell t r (radius_spec h.toScale _)
      · zread [l, r.lifts, lifts_aperture n x, lifts_radius n]
      · zread [lifts_prong h.toScale x]

end Iron

/-! ## Integrating over latitude -/

def probe (n : K) (F : K → K) (z : K) (f : K → K) :=
  reading n (blade F n z) f

def assay (n : K) (F : K → K) (ρ : KS2 → K) (y : KS2) :=
  ∫ᶻ v, n^2 * F (n * dp y v) * ρ v ∂kProb2

/-- Bound in spin mean (L¹). -/
structure Cost (Y : K → KS2) (g : KS2 → K) (b : K) : Prop where
  lifts : Lifts (fun a => g (Y a))
  le : (∫ᶻ a, |g (Y a)| ∂spinZ) ≤ b

variable {ℓ : K}

section
omit [ElemTheory]
namespace Cost

variable {u v : KS2 → K} {b d : K}

section
omit [IntegrationTheory] [GenericTheory]

theorem mono (h : Cost Y u b) (le : b ≤ d) : Cost Y u d :=
  ⟨h.lifts, h.le.trans le⟩

theorem zero (p : 0 ≤ b) : Cost Y 0 b :=
  ⟨by simpa only [Pi.zero_apply] using (show Lifts (fun _ : K => (0:K)) by zread),
   by simpa using p⟩

theorem mul (h : Cost Y u b) (z : K) : Cost Y (fun x => z * u x) (|z| * b) where
  lifts := by zread [h.lifts]
  le := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.le (abs_nonneg z))
    zmerge spinZ; exact fun _ _ => abs_mul ..

end

theorem add (h : Cost Y u b) (g : Cost Y v d) : Cost Y (u+v) (b+d) where
  lifts := by simp only [Pi.add_apply]; zread [h.lifts, g.lifts]
  le := by
    refine le_trans ?_ (add_le_add h.le g.le)
    simp only [Pi.add_apply]
    zmerge spinZ
    · exact fun _ _ => abs_add_le ..
    · zread [h.lifts, g.lifts]
    · zread [h.lifts, g.lifts]

theorem sub (h : Cost Y u b) (g : Cost Y v d) : Cost Y (u-v) (b+d) := by
  have p : Cost Y (fun x => -v x) d := by simpa using g.mul (-1)
  rw [sub_eq_add_neg]; exact h.add p

theorem latitude_sum {g : K → KS2 → K} (p : 0 < ℓ)
    (l : Lifts (fun t : K × K => g t.1 (Y t.2)))
    (hb : 0 ≤ b) (bound : ∀ t, Cost Y (g t) (b * E t)) :
    Cost Y (fun x => ∫ᶻ t, g t x ∂latitude ℓ) (b*2) where
  lifts := by zread [l]
  le := by
    have := latitude_pos p
    calc
      _ ≤ ∫ᶻ a, (∫ᶻ t, |g t (Y a)| ∂latitude ℓ) ∂spinZ := by
        zmerge spinZ
        · intro a _; zmerge (latitude ℓ)
          · exact fun _ _ => le_rfl
          · zread [l]
          · zread [l]
        · zread [l]
        · zread [l]
      _ ≤ b * integralZ (latitude ℓ) E := by
        rewrite [swap (by zread [l])]
        zmerge (latitude ℓ)
        · exact fun t _ => (bound t).le
        · zread [l]
        · zread [lifts_E]
      _ ≤ _ := mul_le_mul_of_nonneg_left (box_E ..) hb

end Cost

structure Ribbon (ρ : KS2 → K) : Prop where
  lifts : Lifts ρ
  support (x : KS2) : ρ x ≠ 0 → |height x| ≤ 1/2

structure Pattern (ρ : KS2 → K) (ℓ k T : K) : Prop extends Ribbon ρ where
  pos : 0 < T
  zyg (t : K) : Zyg (T / weight t) (band ρ ℓ t)
  polar : vert k ≠ 0 → ∀ t φ, band ρ ℓ t φ = band ρ ℓ t 0

variable {ρ : KS2 → K}

theorem Ribbon.marginal (h : Ribbon ρ) (p : 0 < ℓ) : Lifts (marginal ρ ℓ) := by
  rw [funext (marginal_lat p h.lifts h.support)]
  zread [band_lifts (ℓ := ℓ) h.lifts]

section
omit [IntegrationTheory] [GenericTheory]

theorem Pattern.band (h : Pattern ρ ℓ k T) (t : K) :
    Trace k (T / weight t) (band ρ ℓ t) where
  toZyg := h.zyg t
  pos := div_pos h.pos (weight_pos _)
  lifts := by zread [band_lifts (ℓ := ℓ) h.lifts]
  per := band_per _
  polar v := h.polar v t

theorem Ribbon.outside (h : Ribbon ρ) {t} (e : ¬ |ℓ*t| ≤ 1/2) :
    band ρ ℓ t = 0 :=
  funext fun _ => not_ne_iff.mp (fun w => e (band_support h.support w))

theorem probe_zero (n : K) (F : K → K) (z : K) : probe n F z 0 = 0 := by
  funext _; simp [probe, reading]

end

theorem Pattern.marginal (h : Pattern ρ ℓ k T) (p : 0 < ℓ) {b : K} (hb : 0 < b)
    (m : Zyg b (marginal ρ ℓ)) : Trace k b (marginal ρ ℓ) where
  toZyg := m
  pos := hb
  lifts := h.toRibbon.marginal p
  per _ := integralZ_congr (fun _ _ => band_per ..)
  polar v _ := integralZ_congr (fun _ _ => h.polar v ..)

theorem Packet.lifts_signal (h : Packet n D F) (l : Lifts ρ) (ℓ : K) :
    Lifts (fun p : K × K × KS2 => probe n F p.1 (band ρ ℓ p.2.1) p.2.2) := by
  unfold probe reading
  zread [h.lifts_blade, band_lifts (ℓ := ℓ) l]

theorem Packet.assay_eq [KBridgeTheory] (h : Packet n D F) (p : 0 < ℓ) (l : Lifts ρ) :
    assay n F ρ = fun y =>
      ∫ᶻ t, probe n F (ℓ*t) (band ρ ℓ t) y ∂latitude ℓ := by
  funext y
  unfold assay probe reading
  rewrite [sphere_lat p (by zread [l, lifts_dp, h.lifts])]
  zmerge (latitude ℓ)
  intro t _
  zmerge circle
  intro φ _
  unfold blade phase band
  karith

theorem Packet.probe_marginal (h : Packet n D F) (p : 0 < ℓ) (m : Ribbon ρ) (z : K) :
    probe n F z (marginal ρ ℓ) = fun y =>
      ∫ᶻ t, probe n F z (band ρ ℓ t) y ∂latitude ℓ := by
  funext y
  rewrite [funext (marginal_lat p m.lifts m.support)]
  unfold probe reading
  calc
    _ = ∫ᶻ φ, (∫ᶻ t, n^2 * (blade F n z y φ * band ρ ℓ t φ) ∂latitude ℓ) ∂circle := by
      zmerge circle; intro φ _
      zmerge (latitude ℓ); exact fun _ _ => rfl
    _ = _ := by
      rewrite [swap (by zread [h.lifts_blade, band_lifts (ℓ := ℓ) m.lifts])]
      zmerge (latitude ℓ); intro t _
      zmerge circle; exact fun _ _ => rfl

end

namespace Packet

theorem probe_bound (h : Packet n D F) (t : Trace k T f) (r : Round x k Y)
    (hz : |z| ≤ 1/2) :
    Cost Y (probe n F z f)
      (c 10.04 * D * T * bonus n z ^ 15 * veilPitch n x k) where
  lifts := by
    unfold probe
    zread [(h.iron hz).lifts_reading t.lifts, r.lifts]
  le := by
    refine ((h.iron hz).trace t r).trans ?_
    ktropic [h.nn, t.pos, (bonus_bounds h.toScale z).1, veilPitch_nn h.toScale x k]

theorem probe_diff (h : Packet n D F) (t : Trace k T f) (r : Round x k Y)
    (hz : |z| ≤ 1/2) :
    Cost Y (probe n F z f - probe n F 0 f)
      (c 10.05 * D * T * bonus n z ^ 15 * veilPitch n x k * (n * |z|)) := by
  have b := (bonus_bounds h.toScale z).1
  have g := veilPitch_nn h.toScale x k
  rcases le_total 1 (n * |z|) with d|d
  · apply ((h.probe_bound t r hz).sub (h.probe_bound t r (z := 0) (by norm_num))).mono
    ktropic [d, h.nn, t.pos, b, g, bonus_zero n]
  have e := h.iron_diff hz d
  rewrite [show probe n F z f - probe n F 0 f =
    reading n (fun y φ => blade F n z y φ - blade F n 0 y φ) f by
      funext y
      rw [Pi.sub_apply]; unfold probe reading
      zmerge circle; intro φ _; rw [sub_mul, mul_sub]]
  exact ⟨by zread [e.lifts_reading t.lifts, r.lifts],
    (e.trace t r).trans (by ktropic [h.nn, t.pos, b, g, h.pos])⟩

omit [ElemTheory] [IntegrationTheory] [GenericTheory] in
theorem lip_param {ρ : KS2 → K} (lip : ∀ t, Lip (T / weight t) (band ρ ℓ t)) : 0 ≤ T := by
  have v := (abs_nonneg _).trans ((lip 0).value 0)
  simpa [weight] using v

omit [ElemTheory] [IntegrationTheory] [GenericTheory] in
private theorem amortize (hp : Scale n) (p : 0 < ℓ) (t : K) :
    1 ≤ bonus n (ℓ*t) ∧
    bonus n (ℓ*t)^15 * (1+|t|) ≤ c 10 * bonus n ℓ ^ 15 * E t * weight t := by
  have a := bonus_bounds hp ℓ
  have b := bonus_bounds hp (ℓ*t)
  refine ⟨b.1, ?_⟩
  rw [abs_of_pos p] at a
  rw [abs_mul, abs_of_pos p] at b
  unfold E weight
  ktropic [a, b, p, hp.pos]

variable [KBridgeTheory] {ρ : KS2 → K}

theorem assay_lip (h : Packet n D F) (p : 0 < ℓ) (m : Ribbon ρ)
    (lip : ∀ t, Lip (T / weight t) (band ρ ℓ t))
    {a : K} (he : height y = dp x (normal k a)) :
    |assay n F ρ y| ≤ c 10.07 * D * T * bonus n ℓ ^ 15 * veilNode n x k a := by
  have b := (bonus_bounds h.toScale ℓ).1
  have g := veilNode_nn h.toScale x k a
  have u := lip_param lip
  rewrite [h.assay_eq p m.lifts]
  refine (lat_bound p (by zread [h.lifts_signal m.lifts ℓ])
    (T := c 10.06 * D * T * bonus n ℓ ^ 15 * veilNode n x k a)
    (by ktropic [h.nn, u, b, g]) ?_).trans (by ktropic [h.nn, u, b, g])
  intro t
  by_cases hz : |ℓ*t| ≤ 1/2
  · refine ((h.iron hz).lip (by zread [band_lifts (ℓ := ℓ) m.lifts]) (band_per t)
      (lip t) he).trans ?_
    ktropic [amortize h.toScale p t, h.nn, u, b, g, E_pos t, weight_pos t]
  · rw [m.outside hz, probe_zero, Pi.zero_apply, abs_zero]
    ktropic [h.nn, u, b, g, E_pos t]

theorem assay_trace (h : Packet n D F) (p : 0 < ℓ) (m : Pattern ρ ℓ k T)
    (r : Round x k Y) :
    Cost Y (assay n F ρ)
      (c 10.07 * D * T * bonus n ℓ ^ 15 * veilPitch n x k) := by
  have b := (bonus_bounds h.toScale ℓ).1
  have g := veilPitch_nn h.toScale x k
  rewrite [h.assay_eq p m.lifts]
  refine (Cost.latitude_sum p (by zread [r.lifts, h.lifts_signal m.lifts ℓ])
    (b := c 10.06 * D * T * bonus n ℓ ^ 15 * veilPitch n x k)
    (by ktropic [h.nn, m.pos, b, g]) ?_).mono (by ktropic [h.nn, m.pos, b, g])
  intro t
  by_cases hz : |ℓ*t| ≤ 1/2
  · apply (h.probe_bound (m.band t) r hz).mono
    ktropic [amortize h.toScale p t, h.nn, m.pos, b, g, E_pos t, weight_pos t]
  · rw [m.outside hz, probe_zero]
    exact Cost.zero (by ktropic [h.nn, m.pos, b, g, E_pos t])

theorem assay_diff (h : Packet n D F) (p : 0 < ℓ) (m : Pattern ρ ℓ k T)
    (r : Round x k Y) :
    Cost Y (assay n F ρ - probe n F 0 (marginal ρ ℓ))
      (c 10.07 * D * T * bonus n ℓ ^ 15 * veilPitch n x k * (n*ℓ)) := by
  let g t := probe n F (ℓ*t) (band ρ ℓ t) - probe n F 0 (band ρ ℓ t)
  have b := (bonus_bounds h.toScale ℓ).1
  have u := veilPitch_nn h.toScale x k
  rewrite [show assay n F ρ - probe n F 0 (marginal ρ ℓ) =
    fun y => ∫ᶻ t, g t y ∂latitude ℓ by
      funext y
      rewrite [Pi.sub_apply, h.assay_eq p m.lifts, h.probe_marginal p m.toRibbon]
      zmerge (latitude ℓ); exact fun _ _ => rfl]
  refine (Cost.latitude_sum p (g := g) ?_
    (b := c 10.06 * D * T * bonus n ℓ ^ 15 * veilPitch n x k * (n*ℓ))
    (by ktropic [h.nn, m.pos, b, u, h.pos, p]) ?_).mono (by ktropic [h.nn, m.pos, b, u, h.pos, p])
  · simp only [g, Pi.sub_apply]
    zread [r.lifts, h.lifts_signal m.lifts ℓ]
  · intro t
    by_cases hz : |ℓ*t| ≤ 1/2
    · apply (h.probe_diff (m.band t) r hz).mono
      rewrite [abs_mul, abs_of_pos p]
      ktropic [amortize h.toScale p t, h.nn, m.pos, b, u, E_pos t, weight_pos t, h.pos, p]
    · unfold g; rw [m.outside hz, probe_zero, probe_zero, sub_self]
      exact Cost.zero (by ktropic [h.nn, m.pos, b, u, E_pos t, h.pos, p])

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge
