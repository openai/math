module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Aster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Course
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Peak
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Either side of a split

The radial gap between a wall arm and the bridge ridge. Key to using a
split for the overlay: at either wall edge a crossing is separated from
the split latitude **in a prescribed direction**. Compute in the meridian,
retaining the steep profile in radial velocity at the turn but otherwise
discarding corrections of lower order. See ADS rgeo; here we have
specific wall and split parameters. `Screen` allows configuration
errors, and `scene` gives the estimates for use in K. We also
include an estimate `cap` for going back to launch on a wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Splitters

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealLinear TrigBox

section
open Set Real Bridge

abbrev Small (p : ℝ) := p ∈ Ioc 0 1e-20
abbrev Band (p a : ℝ) := a ∈ Icc (-p) (2*p)

variable {p a t : ℝ}

def wave (v x : ℝ) := 0.116*cosh x + v*sinh x

lemma tiny (h : Small p) : √p ≤ 1e-10 ∧ 1e10*p ≤ √p := by
  have h' : √p ≤ 1e-10 := Real.sqrt_le_iff.mpr ⟨by karith, by karith [h.2]⟩
  exact ⟨h', by karith [h' * Real.sqrt_nonneg p, Real.sq_sqrt h.1.le]⟩

lemma a_small (h : Small p) (k : Band p a) : a/√p ∈ Icc (-1e-10) 2e-10 := by
  have l := sqrt_pos.mpr h.1
  constructor
  · exact (le_div_iff₀ l).mpr (by rlinear [k.1, (tiny h).2])
  · exact (div_le_iff₀ l).mpr (by rlinear [k.2, (tiny h).2])

lemma vel_range (h : Small p) (k : Band p a) :
    vel p a ∈ Icc 0.000099 0.000101 := by
  change (0.0001 - a/√p) ∈ _
  rlinear [a_small h k]

lemma center_bound (w : Copy) : |center w a| ≤ |a| := by
  have : |sin a| ≤ |a| := abs_sin_le_abs
  cases w
  · exact ((congrArg abs (one_mul (sin a))).trans_le this)
  · change |-1*sin a| ≤ _
    rwa [neg_one_mul, abs_neg]

lemma tip_close (h : Small p) (w : Copy) :
    |tip p w - 0.116| ≤ p := by
  have : p^10 ≤ p := pow_le_of_le_one h.1.le (by karith [h.2]) (by decide)
  unfold tip
  split <;> rlinear [this, pow_nonneg h.1.le 10, h.1]

lemma wave_close (h : Small p) (k : Band p a) (w : Copy) (l : |t| ≤ 1.18) :
    |radial p w a t - wave (vel p a) t| ≤ 10*p := by
  have e : radial p w a t - wave (vel p a) t =
      center w a + ((tip p w - 0.116) - center w a)*cosh t := by
    change (center w a + _ * cosh t + vel p a * sinh t) - _ = _
    unfold wave
    karith
  rw [e]
  have c := center_bound (a := a) w
  have r : t ∈ Icc (-1.18) 1.18 := abs_le.mp l
  have b : |cosh t| ≤ 2 := by trigbox [r]
  have d : |((tip p w - 0.116) - center w a)*cosh t| ≤ (3*p)*2 := by
    rw [abs_mul]
    exact mul_le_mul (by rlinear [tip_close h w, k.1, k.2, c]) b (abs_nonneg _) (by karith [h.1])
  rlinear [d, c, k.1, k.2]

variable {v x y z : ℝ}

/-- MVT in a box (either orientation). -/
lemma between {f f' : ℝ → ℝ} {a b : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ∃ t ∈ Icc a b, f y - f x = f' t * (y - x) := by
  wlog h : x ≤ y generalizing x y
  · obtain ⟨t, u, e⟩ := this hy hx (le_of_not_ge h)
    exact ⟨t, u, by karith [e]⟩
  obtain ⟨t, u, e⟩ := secant h fun t ht => df t (Icc_subset_Icc hx.1 hy.2 ht)
  exact ⟨t, Icc_subset_Icc hx.1 hy.2 u, e⟩

lemma sec_cos (hx : x ∈ Icc 0.5 1.2) (hy : y ∈ Icc 0.5 1.2) :
    0.4*|y-x| ≤ |cos y - cos x| := by
  obtain ⟨t, u, e⟩ := between hx hy (fun t _ => hasDerivAt_cos t)
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (by trigbox [u]) (abs_nonneg _)

abbrev Mid (v : ℝ) := v ∈ Icc (-0.00011) 0.00011

lemma wave_lip (h : Mid v) (hx : x ∈ Icc 0.5 1.2) (hy : y ∈ Icc 0.5 1.2) :
    |wave v y - wave v x| ≤ |y-x| := by
  obtain ⟨t, u, e⟩ := between hx hy (f := wave v) (f' := fun t => _)
    (fun t _ => ((hasDerivAt_cosh t).const_mul _).add ((hasDerivAt_sinh t).const_mul v))
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by trigbox [u, h])

-- cosine of wall time versus latitude at bridge

lemma time_gap (h : Small p) (ht : t ∈ Icc 0 1.18) (hy : y ∈ Icc 0.39 0.94)
    (c : |cos t - sin y| ≤ 10*p) (hv : Mid v) :
    |wave v t - ridge 0.24 y - wallGap v y| ≤ 25*p := by
  have r : π/2 - y ∈ Icc 0.5 1.2 := by trigbox [hy]
  have s : t ∈ Icc 0.5 1.2 := by
    refine ⟨?_, by rlinear [ht]⟩
    by_contra! e
    have u : t ∈ Icc 0 0.5 := ⟨ht.1, e.le⟩
    have : 0.01 ≤ |cos t - sin y| := by trigbox [u, hy]
    rlinear [this, c, h.2]
  have a := sec_cos r s
  rw [cos_pi_div_two_sub] at a
  change |_ - (wave v (π/2-y) - _)| ≤ _
  rlinear [c, a, wave_lip hv r s]

lemma gap_neg (h : Mid v) (hy : y ∈ Icc 0.39 0.551) :
    wallGap v y ≤ -0.001 := by
  rcases le_total y 0.54 with l|l
  · exact wallGap_low h ⟨hy.1, l⟩
  · have g : wallGap v 0.551 ≤ -0.001 := by
      unfold wallGap ridge lap
      trigbox [h]
    rlinear [wallGap_strong h l (by rlinear) hy.2, g, hy]

lemma gap_sec (h : Mid v) (hx : x ∈ Icc 0.54 0.97) (hy : y ∈ Icc 0.54 0.97) :
    ∃ f ∈ Icc 0.06 4, wallGap v y - wallGap v x = f*(y-x) := by
  obtain ⟨t, u, e⟩ := between hx hy (fun t l => wallGap_deriv v (by rlinear [l]))
  exact ⟨_, ⟨wallGapRate_pos h u, by unfold wallGapRate rate lap lapRate; trigbox [u, h]⟩, e⟩

lemma gap_shift {w : ℝ} :
    wallGap v y = wallGap w y + (v - w) * sinh (π/2-y) := by
  unfold wallGap
  karith

/-- The two arms differ in the sign of the velocity to use in
the comparison. We work with a split/calibration pair `(x, w)`
chosen in concert with the arm velocity `v`.

This statement is about the **gap itself** as opposed to the location
of the zero, and is quantitative enough for perturbations and
skirts of the panels. -/
lemma split_gap {R w : ℝ} (h : Small p) (hv : Mid v) (hw : Mid w)
    (ht : t ∈ Icc 0 1.18) (hx : x ∈ Icc 0.54 0.97)
    (o : wallGap w x = 0) (hy : y ∈ Icc 0.54 0.94)
    (c : |cos t - sin y| ≤ 10*p) (r : |R - wave v t| ≤ 20*p) :
    ∃ f ∈ Icc 0.06 4, ∃ k ∈ Icc 0.5 2,
      |R - ridge 0.24 y - (f*(y-x) + (v-w)*k)| ≤ 45*p := by
  obtain ⟨f, b, e⟩ := gap_sec hw hx (show y ∈ _ by rlinear [hy])
  have sy : sinh (π/2-y) ∈ Icc 0.5 2 := by trigbox [hy]
  refine ⟨f, b, _, sy, ?_⟩
  rlinear [time_gap h ht (by rlinear [hy]) c hv,
    gap_shift (v := v) (w := w) (y := y), o, e, r]

lemma mid_vel (h : Small p) : Mid (midpointVelocity p) := by
  unfold Mid midpointVelocity
  rlinear [(tiny h).1, sqrt_nonneg p]

lemma ahead {f k : ℝ} (h : Small p) (l : f ∈ Icc 0.06 4)
    (r : k ∈ Icc 0.5 2) (m : -1000*p ≤ y) (j : 0.09*√p ≤ x) :
    1e7*p ≤ f*y + x*k := by
  have f0 : 0 ≤ f := by rlinear [l]
  have x0 : 0 ≤ x := by rlinear [j, sqrt_nonneg p]
  karith [m * f0, l.2 * h.1.le, r.1 * x0, j, (tiny h).2, h.1]

lemma plus_vel (h : Small p) (l : a ≤ 0.41*p) :
    0.09*√p ≤ vel p a - midpointVelocity p := by
  have : a/√p ≤ 0.41*√p := (div_le_iff₀ (sqrt_pos.mpr h.1)).mpr (by
    karith [l, sq_sqrt h.1.le])
  change _ ≤ (0.0001 - a/√p) - (0.0001 - √p/2)
  rlinear [this]

lemma minus_vel (h : Small p) (l : 0.59*p ≤ a) :
    0.09*√p ≤ midpointVelocity p - vel p a := by
  have : 0.59*√p ≤ a/√p := (le_div_iff₀ (sqrt_pos.mpr h.1)).mpr (by
    karith [l, sq_sqrt h.1.le])
  change _ ≤ (0.0001 - √p/2) - (0.0001 - a/√p)
  rlinear [this]

lemma close_vel (h : Small p) (l : Band p a) :
    |vel p a - midpointVelocity p| ≤ 2e-10 := by
  change |(0.0001 - a/√p) - (0.0001 - √p/2)| ≤ _
  rlinear [a_small h l, (tiny h).1, sqrt_nonneg p]

/-! ## Roof contribution

For the wall roof the choice of arm and edge is fixed; it
dominates the bridge ridge when crossing and onward. Check also
the portions away from the splits, including the cutoff regions
in the arguments. -/

lemma cos_near (h : Small p) (l : Band p a) :
    cos a ∈ Icc (1-p) 1 := by
  refine ⟨?_, cos_le_one _⟩
  have d : a^2 ≤ (2*p)^2 := sq_le_sq.mpr (by rlinear [l.1, l.2])
  karith [one_sub_sq_div_two_le_cos (x := a), d, h.2 * h.1.le, h.1]

private def clamp (p a z : ℝ) :=
  min (1 - p^3) (max 0.39 (|z| / cos a))

lemma clamp_range (h : Small p) : 1-p^3 ∈ Icc 0.99 1 := by
  have q : p ∈ Icc 0 1e-10 := by rlinear [h.1, h.2]
  have : p^3 ≤ p := pow_le_of_le_one q.1 (by rlinear [q]) (by decide)
  rlinear [this, q, pow_nonneg q.1 3]

lemma crown_spec (z : ℝ) (h : crownY z < 0.96) : |z| = sin (crownY z) := by
  unfold crownY at *
  rcases le_total |z| (sin 0.96) with l|l
  · rw [min_eq_right l, sin_arcsin (by rlinear) (l.trans (sin_le_one _))]
  · rw [min_eq_left l, arcsin_sin (by trigbox) (by trigbox)] at h
    exact h.false.elim

lemma speed_range (h : Small p) (w : Copy) (l : Band p a)
    (s : |t| ≤ 1.16) :
    |radialDot p w a t| ≤ 0.2 ∧
    (|t| ∈ Ioo 1 1.006 →
      |radialDot p w a t| ≤ 0.142 ∧
      0.82 ≤ |cos a*sin t| ∧ 0.1 ≤ cos a*sin t*t) := by
  have c : tip p w - center w a ∈ Icc 0.115 0.117 := by
    rlinear [tip_close h w, center_bound (a := a) w, l.1, l.2, h.2]
  have q : t ∈ Icc (-1.16) 1.16 := abs_le.mp s
  have v := vel_range h l
  have u : a ∈ Icc (-1e-10) 1e-10 := by rlinear [l.1, l.2, h.2]
  have e : radialDot p w a t = (tip p w - center w a)*sinh t + vel p a*cosh t := rfl
  rw [e]
  constructor
  · trigbox [c, q, v]
  · intro d
    have : t ∈ Icc (-1.006) (-1) ∨ t ∈ Icc 1 1.006 := by rlinear [d]
    rcases this with r|r <;> trigbox [c, r, v, u]

lemma radial_range (h : Small p) (w : Copy) (l : Band p a)
    (s : |t| ≤ 1.18) : radial p w a t ∈ Icc 0.114 0.21 := by
  have q : t ∈ Icc (-1.18) 1.18 := abs_le.mp s
  have : wave (vel p a) t ∈ Icc 0.115 0.209 := by
    unfold wave
    trigbox [vel_range h l, q]
  rlinear [this, wave_close h l w s, h.2]

lemma small_lat_gap (hy : y ∈ Icc 0 0.401) :
    0.2102 ≤ ridge 0.24 y := by
  unfold ridge lap
  trigbox [hy]

lemma large_lat_gap (hy : y ∈ Icc 0.94 0.96) :
    ridge 0.24 y ≤ 0.07 := by
  unfold ridge lap
  trigbox [hy]

lemma low_minus (h : Small p) :
    low p .minus ∈ Icc 0 (0.41*p) := by
  have u : p^17 ≤ p := pow_le_of_le_one h.1.le (by rlinear [h.2]) (by decide)
  have e : p^18 ≤ p*1e-20 := by
    have m := u.trans h.2
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left m h.1.le
  change 0.25*p+p^18 ∈ _
  rlinear [pow_nonneg h.1.le 18, h.1, e]

private lemma clamp_mid (h : Small p) (l : Band p a) (b : crownY z ∈ Icc 0.401 0.94) :
    |clamp p a z - sin (crownY z)| ≤ 10*p := by
  have v : sin (crownY z) ∈ Icc 0.39 0.82 := by trigbox [b]
  have c := cos_near h l
  have c0 : 0 < cos a := by rlinear [c, h.2]
  have d := crown_spec z (by rlinear [b])
  unfold clamp
  rw [d]
  have v0 : 0 ≤ sin (crownY z) := by rlinear [v]
  have c5 : 0.5 ≤ cos a := by rlinear [c, h.2]
  have f : sin (crownY z) ≤ sin (crownY z) / cos a :=
    (le_div_iff₀ c0).mpr (by karith [v0 * c.2])
  have g : sin (crownY z) / cos a ≤ sin (crownY z) + 10*p :=
    (div_le_iff₀ c0).mpr (by karith [c.1 * v0, h.1.le * v.2, h.1.le * c5, h.1])
  rlinear [f, g, v, clamp_range h, h.1]

private lemma roof_point (h : Small p) (z : ℝ) :
    rooflet p |z| ∈ Icc 0.114 0.21 ∧
    (crownY z ∈ Icc 0.401 0.94 →
      ∃ a ∈ Icc 0 (0.41*p), ∃ t ∈ Icc 0 1.18,
        |cos t - sin (crownY z)| ≤ 10*p ∧
        |rooflet p |z| - wave (vel p a) t| ≤ 20*p) := by
  let a := low p .minus
  let t := arccos (clamp p a z)
  have pa := low_minus h
  have l : Band p a := ⟨by rlinear [pa.1, h.1], pa.2.trans (by rlinear [h.1])⟩
  have q : clamp p a z ∈ Icc 0.39 1 := by
    unfold clamp
    rlinear [clamp_range h]
  have s : t ∈ Icc 0 1.18 := by
    refine ⟨arccos_nonneg _, (arccos_le_arccos q.1).trans ?_⟩
    rw [arccos_eq_pi_div_two_sub_arcsin]
    trigbox
  have b : |t| ≤ 1.18 := by rlinear [s]
  have e := radial_range h .minus l b
  have e' : rooflet p |z| = radial p .minus a t :=
    min_eq_right (e.2.trans (by rlinear))
  rw [e']
  refine ⟨e, fun hy => ⟨a, pa, t, s, ?_, (wave_close h l .minus b).trans (by rlinear [h.1])⟩⟩
  unfold t
  rw [cos_arccos (by rlinear [q]) q.2]
  exact clamp_mid h l hy

lemma vel_mid (h : Small p) (l : Band p a) : Mid (vel p a) :=
  Icc_subset_Icc (by rlinear) (by rlinear) (vel_range h l)

theorem roof_hush (h : Small p) (hz : crownY z ≤ 0.551) :
    rooflet p |z| ≤ ridge 0.24 (crownY z) - 0.0002 := by
  obtain ⟨b, m⟩ := roof_point h z
  have y := crownY_bounds z
  rcases le_total (crownY z) 0.401 with d|d
  · rlinear [small_lat_gap ⟨y.1, d⟩, b]
  · obtain ⟨a, l, t, s, c, r⟩ := m (by rlinear [d, hz])
    have v : Mid (vel p a) :=
      vel_mid h ⟨by rlinear [l.1, h.1], l.2.trans (by rlinear [h.1])⟩
    have n : 0.39 ≤ crownY z := by rlinear [d]
    rlinear [time_gap h s (by rlinear [hz, d]) c v, gap_neg v ⟨n, hz⟩, r, h.2]

theorem roof_defeat (h : Small p) (hz : y1 p - 1000*p ≤ crownY z) :
    ridge 0.24 (crownY z) + 1e6*p ≤ rooflet p |z| := by
  obtain ⟨b, m⟩ := roof_point h z
  have y := crownY_bounds z
  rcases le_total 0.94 (crownY z) with d|d
  · rlinear [large_lat_gap ⟨d, y.2⟩, b, h.2]
  · have u := y1_bounds p
    have v : crownY z ∈ Icc 0.54 0.94 := by rlinear [d, u, hz, h.2]
    obtain ⟨a, l, t, s, c, r⟩ := m (by rlinear [v])
    obtain ⟨f, lf, k, lk, e⟩ := split_gap h
      (vel_mid h ⟨by rlinear [l.1, h.1], l.2.trans (by rlinear [h.1])⟩)
      (mid_vel h) s (x := y1 p) (by rlinear [u])
      (y1_gap ⟨h.1.le, (by rlinear [h.2])⟩) v c r
    have m0 : -1000*p ≤ crownY z - y1 p := by rlinear [hz]
    rlinear [ahead h lf lk m0 (plus_vel h l.2), h.1, e]

/-! ## Approximate positions on either arm -/

variable {R : ℝ}

/-- Split comparison, phrased independently of the arm. -/
def Comparison {F : Type} [Field F] [LinearOrder F]
    (p a t y g : F) : Prop :=
  |y-g| ≤ 0.0005 ∧
  (a < 0.41*p → 2*p ≤ |y-g| ∧ (y-g)*t ≤ -p) ∧
  (0.59*p < a → 2*p ≤ |y-g| ∧ p ≤ (y-g)*t)

structure Screen (p a t R z : ℝ) : Prop where
  angle : Band p a
  time : |t| ≤ 1.16
  radial : |R - wave (vel p a) t| ≤ 20*p
  vertical : |z - cos t| ≤ 10*p

namespace Screen

lemma of_close (h : Small p) (k : Band p a) (l : |t| ≤ 1.16) (w : Copy)
    (r : |R - Wall.radial p w a t| ≤ 5*p)
    (c : |z - cos a * cos t| ≤ 5*p) : Screen p a t R z := by
  refine ⟨k, l, by rlinear [r, wave_close h k w (l.trans (by rlinear)), h.1], ?_⟩
  have b : |cos a * cos t - cos t| ≤ p := by
    rw [← sub_one_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (by rlinear [cos_near h k])
  rlinear [b, c, h.1]

variable (s : Screen p a t R z) (h : Small p)
include s h

lemma range : R ∈ Icc 0.114 0.209 := by
  have q : t ∈ Icc (-1.16) 1.16 := abs_le.mp s.time
  have : wave (vel p a) t ∈ Icc 0.115 0.208 := by
    unfold wave
    trigbox [vel_range h s.angle, q]
  rlinear [this, s.radial, h.2]

lemma height : 0.399 ≤ z := by
  have q : t ∈ Icc (-1.16) 1.16 := abs_le.mp s.time
  have : 0.3991 ≤ cos t := by trigbox [q]
  rlinear [this, s.vertical, h.2]

lemma lat : 0.409 ≤ crownY z := by
  by_contra! l
  have u : crownY z ∈ Icc 0 0.409 := ⟨(crownY_bounds _).1, l.le⟩
  have : sin (crownY z) ≤ 0.398 := by trigbox [u]
  rlinear [crown_spec z (l.trans (by rlinear)), this, s.height h]

lemma end_lat (d : 1.129 ≤ |t|) : crownY z ≤ 0.443 := by
  have n : |t| ∈ Icc 1.129 1.16 := ⟨d, s.time⟩
  have : cos t ≤ 0.428 := by rw [← cos_abs]; trigbox [n]
  have b : |z| ≤ 0.4281 := by rlinear [s.vertical, h.2, this, s.height h]
  exact (arcsin_le_arcsin ((min_le_right _ _).trans b)).trans (by trigbox)

omit s h in
def arm (t x : ℝ) : ℝ := if 0 ≤ t then x else -x

lemma arm_mid : Mid (arm t (vel p a)) := by
  unfold arm
  split <;> constructor <;> rlinear [vel_range h s.angle]

lemma abscos (hy : crownY z ≤ 0.94) : |cos |t| - sin (crownY z)| ≤ 10*p := by
  rw [← crown_spec _ (by rlinear [hy]), cos_abs]
  rlinear [s.vertical, s.height h]

omit h in
lemma arm_rad : |R - wave (arm t (vel p a)) (|t|)| ≤ 20*p := by
  unfold arm
  split
  · rename_i e
    rw [abs_of_nonneg e]
    exact s.radial
  · rename_i e
    unfold wave
    rw [abs_of_neg (lt_of_not_ge e), cosh_neg, sinh_neg, neg_mul_neg]
    exact s.radial

lemma low_gap (d : crownY z ≤ 0.551) : R ≤ ridge 0.24 (crownY z) - 0.0009 := by
  have x := s.arm_mid h
  have m : crownY z ∈ Icc 0.39 0.94 := by rlinear [d, s.lat h]
  rlinear [time_gap h ⟨abs_nonneg _, s.time.trans (by rlinear)⟩ m (s.abscos h m.2) x,
    gap_neg x ⟨m.1, d⟩, s.arm_rad, h.2]

variable (near : |R - ridge 0.24 (crownY z)| ≤ 1000*p)
include near

private lemma near_mid : crownY z ∈ Icc 0.551 0.94 := by
  constructor
  · by_contra! e
    rlinear [s.low_gap h e.le, near, h.2]
  · by_contra! e
    rlinear [large_lat_gap ⟨e.le, (crownY_bounds z).2⟩, s.range h, near, h.2]

omit near s h in
def cut (p t : ℝ) := if 0 ≤ t then y1 p else y2 p

lemma close_split :
    |crownY z - cut p t| ≤ 1e-8 ∧
    (0.09*√p ≤ arm t (vel p a) - arm t (midpointVelocity p) →
      crownY z ≤ cut p t - 999*p) ∧
    (0.09*√p ≤ arm t (midpointVelocity p) - arm t (vel p a) →
      cut p t + 999*p ≤ crownY z) := by
  have x : cut p t ∈ Icc 0.54 0.97 := by
    unfold cut
    split <;> rlinear [y1_bounds p, y2_bounds p]
  have v : Mid (arm t (midpointVelocity p)) := by
    unfold arm
    have u := mid_vel h
    split <;> constructor <;> rlinear [u.1, u.2]
  have o : wallGap (arm t (midpointVelocity p)) (cut p t) = 0 := by
    have q : p ∈ Icc 0 1e-12 := by rlinear [h.1, h.2]
    unfold arm cut
    split
    · exact y1_gap q
    · exact y2_gap q
  have m := s.near_mid h near
  obtain ⟨f, l, k, r, e⟩ := split_gap h (s.arm_mid h) v
    ⟨abs_nonneg _, s.time.trans (by rlinear)⟩ x o
    (by rlinear [m]) (s.abscos h m.2) s.arm_rad
  have b : |(arm t (vel p a) - arm t (midpointVelocity p))*k| ≤ 2e-10*2 := by
    rw [abs_mul]
    refine mul_le_mul ?_ (by rlinear [r]) (abs_nonneg _) (by norm_num)
    unfold arm
    split <;> rlinear [close_vel h s.angle]
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have bound : 0.06 * |crownY z - cut p t| ≤ |f*(crownY z - cut p t)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by rlinear [l]) (abs_nonneg _)
    rlinear [bound, e, near, b, h.2]
  · by_contra! n
    have m0 : -1000*p ≤ crownY z - cut p t := by rlinear [n, h.1]
    rlinear [e, near, ahead h l r m0 j, h.1]
  · by_contra! n
    have m0 : -1000*p ≤ cut p t - crownY z := by rlinear [n, h.1]
    have u := ahead h l r m0 j
    rw [← neg_sub (crownY z), mul_neg,
      ← neg_sub (arm t (vel p a)), neg_mul] at u
    rlinear [e, near, u, h.1]

lemma groove : crownY z ∈ Icc 0.5666 0.5695 := by
  have u := (s.close_split h near).1
  unfold cut at u
  split at u <;> rlinear [u, y1_bounds p, y2_bounds p]

lemma contact_time : |t| ∈ Icc 1.001 1.005 := by
  have g := s.groove h near
  have u := s.abscos h (by rlinear [g])
  constructor
  · by_contra! l
    have m : |t| ∈ Icc 0 1.001 := ⟨abs_nonneg _, l.le⟩
    have : 1e-5 ≤ |cos |t| - sin (crownY z)| := by trigbox [m, g]
    rlinear [this, u, h.2]
  · by_contra! l
    have m : |t| ∈ Icc 1.005 1.16 := ⟨l.le, s.time⟩
    have : 1e-5 ≤ |cos |t| - sin (crownY z)| := by trigbox [m, g]
    rlinear [this, u, h.2]

omit s near in
private lemma same_sign (ht : 1 ≤ t) (hg : 999*p ≤ x) : p ≤ x*t := by
  have r : 0 ≤ x := by rlinear [hg, h.1]
  karith [hg, ht * r, h.1]

lemma contact :
    Comparison p a t (crownY z) (y1 p) ∨
    Comparison p a t (crownY z) (y2 p) := by
  have d := s.contact_time h near
  have g := s.close_split h near
  unfold arm cut at g
  split at g
  · rename_i l
    have u : 1 ≤ t := by rlinear [l, d]
    refine .inl ⟨by rlinear [g.1], fun j => ?_, fun j => ?_⟩
    · have r := g.2.1 (plus_vel h j.le)
      have m := same_sign h u (x := -(crownY z - y1 p)) (by rlinear [r])
      exact ⟨by rlinear [r, h.1], by karith [m]⟩
    · have r := g.2.2 (minus_vel h j.le)
      exact ⟨by rlinear [r, h.1], same_sign h u (by rlinear [r])⟩
  · rename_i l
    have u : 1 ≤ -t := by rlinear [l, d]
    refine .inr ⟨by rlinear [g.1], fun j => ?_, fun j => ?_⟩
    · have r := g.2.2 (by rlinear [plus_vel h j.le])
      have m := same_sign h u (x := crownY z - y2 p) (by rlinear [r])
      exact ⟨by rlinear [r, h.1], by karith [m]⟩
    · have r := g.2.1 (by rlinear [minus_vel h j.le])
      have m := same_sign h u (x := -(crownY z - y2 p)) (by rlinear [r])
      exact ⟨by rlinear [r, h.1], by karith [m]⟩

end Screen

end

section
open Ultra ZoomCalc Set Bridge
open scoped ZoomCalc.Ferry

variable [Zoom] {p : ℝ}

lemma roof_reads (h : 0 < p) {z : K} {Z : Hy ℝ} (r : Reads z Z) :
    Reads (roofK p z) (rooflet p Z) :=
  roofK_models h trivial r

lemma roof_bounds (h : Small p) (z : K) :
    (crownYK z < 0.551 →
      roofK p |z| ≤ ridgeK 0.24 (crownYK z) - 0.0002) ∧
    (K.real (y1 p) - 1000*K.real p < crownYK z →
      ridgeK 0.24 (crownYK z) + 1e6*K.real p ≤ roofK p |z|) := by
  ferry [z] via [crownY_reads, ridge_reads, roof_reads]
  · exact fun _ => ⟨fun l => roof_hush h l.le, fun l => roof_defeat h l.le⟩
  · exact h.1

lemma cast_pos (h : Small p) : 0 < K.real p := by
  simpa only [map_zero] using K.real_strictMono h.1

lemma ok {t : K} (b : |t| ≤ 100) : ExpOK t ∧ ExpOK (-t) :=
  ⟨(ExpOK.real 100).of_le (by simpa only [map_ofNat] using (le_abs_self t).trans b),
   (ExpOK.real 100).of_le (by simpa only [map_ofNat] using (neg_le_abs t).trans b)⟩

lemma rates (h : Small p) (w : Copy) (a t : K)
    (b : |t| ≤ 100) :
    a ∈ Ioo (-K.real p) (2*K.real p) → |t| < 1.16 →
    |radialDot (K.real p) w a t| ≤ 0.2 ∧
    (|t| ∈ Ioo 1 1.006 →
      |radialDot (K.real p) w a t| ≤ 0.142 ∧
      0.82 ≤ |a.cos*t.sin| ∧ 0.1 ≤ a.cos*t.sin*t) := by
  ferry [a, t] via [radialDot_read]
  · exact fun _ _ l s => speed_range h w (Ioo_subset_Icc_self l) s.le
  · exact cast_pos h
  · exact (ok b).1
  · exact (ok b).2

lemma latitude (z : K) : 0.549 < crownYK z → 0.52 ≤ |z| := by
  ferry [z] via [crownY_reads]
  intro x hx
  by_contra! e
  have t := Real.arcsin_le_arcsin (show min (Real.sin 0.96) |x| ≤ 0.52 from
    (min_le_right _ _).trans e.le)
  exact hx.not_ge (t.trans (by trigbox))

lemma small_cube (h : Small p) : (K.real p)^3 ≤ K.real p := by
  have : p^3 ≤ p := pow_le_of_le_one h.1.le (by rlinear [h.2]) (by decide)
  simpa only [map_pow] using K.real_strictMono.monotone this

lemma crossing (h : Small p) (w : Copy) (a t R z : K)
    (b : |t| ≤ 100) :
    a ∈ Ioo (-K.real p) (2*K.real p) → |t| < 1.16 →
    |R - radial (K.real p) w a t| < 5*K.real p →
    |z - a.cos*t.cos| < 5*K.real p →
    R ∈ Icc 0.114 0.209 ∧
    0.399 ≤ z ∧ 0.409 ≤ crownYK z ∧
    (1.129 < |t| → crownYK z ≤ 0.443) ∧
    (crownYK z < 0.551 → R ≤ ridgeK 0.24 (crownYK z) - 0.0009) ∧
    (|R - ridgeK 0.24 (crownYK z)| < 1000*K.real p →
      crownYK z ∈ Icc 0.5666 0.5695 ∧
      |t| ∈ Icc 1.001 1.005 ∧
      (Comparison (K.real p) a t (crownYK z) (K.real (y1 p)) ∨
       Comparison (K.real p) a t (crownYK z) (K.real (y2 p)))) := by
  unfold Comparison
  ferry [a, t, R, z] via [radial_read, crownY_reads, ridge_reads]
  · intro a t R z k l r c
    have s := Screen.of_close h (Ioo_subset_Icc_self k) l.le w r.le c.le
    exact ⟨s.range h, s.height h, s.lat h, fun j => s.end_lat h j.le, fun j => s.low_gap h j.le,
      fun n => ⟨s.groove h n.le, s.contact_time h n.le, s.contact h n.le⟩⟩
  · exact cast_pos h
  · exact (ok b).1
  · exact (ok b).2

end

/-!
## Polar cap when following to launch

A companion meridian estimate (away from the bridge). When the angular
time gets shorter, polar sine can't increase on the leading trajectory.
Allow a little increase for launch on the other side of the turn.
-/

section
open Set Real

lemma cap_real {p a x y t s : ℝ} (h : Small p) (l : Band p a)
    (hx : |x - cos a*cos t| < (1e-6*p)^2)
    (hy : |y - cos a*cos s| < (1e-6*p)^2)
    (ht : |t| < 1.16) (hs : |s| < 1.16)
    (d : |s| < |t| ∨ |s| < 1e-5*p) :
    √(1-y^2)/p ≤ √(1-x^2)/p + 0.0005 := by
  have g : cos t ≤ cos s + (1e-5*p)^2 := by
    rcases d with d|d
    · rw [← cos_abs, ← cos_abs s]
      exact (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (ht.le.trans (by trigbox)) d.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have : s^2 ≤ (1e-5*p)^2 := sq_le_sq.mpr (by rlinear [d])
      rlinear [cos_le_one t, one_sub_sq_div_two_le_cos (x := s), this, sq_nonneg s]
  have ca : 0 ≤ cos a := by rlinear [cos_near h l, h.2]
  have b : a ∈ Icc (-1e-10) 1e-10 := by rlinear [l.1, l.2, h.2]
  have r : (1e-6*p)^2 ≤ 0.01 := by
    have q : p ∈ Icc 0 1e-10 := by rlinear [h.1, h.2]
    trigbox [q]
  have xt : t ∈ Icc (-1.16) 1.16 := abs_le.mp ht.le
  have ys : s ∈ Icc (-1.16) 1.16 := abs_le.mp hs.le
  have mx : cos a*cos t ∈ Icc 0.3 1.1 := by trigbox [b, xt]
  have my : cos a*cos s ∈ Icc 0.3 1.1 := by trigbox [b, ys]
  have u : 0 ≤ x+y := by rlinear [mx, my, r, hx, hy]
  have v : x+y ≤ 3 := by rlinear [mx, my, r, hx, hy]
  have e : x-y ≤ 1e-9*p^2 := by
    karith [abs_lt.mp hx |>.2, abs_lt.mp hy |>.1, ca * g,
      (cos_le_one a) * sq_nonneg p, sq_nonneg p]
  rw [div_le_iff₀ h.1, add_mul, div_mul_cancel₀ _ h.1.ne']
  apply sqrt_le_iff.mpr
  refine ⟨by rlinear [h.1, sqrt_nonneg (1-x^2)], ?_⟩
  karith [u * e, v * sq_nonneg p, (sqrt_le_iff.mp (le_refl √(1-x^2))).2,
    h.1.le * sqrt_nonneg (1-x^2), sq_nonneg p]

open Ultra ZoomCalc
open scoped ZoomCalc.Ferry
variable [Zoom] {p : ℝ}
lemma cast_tiny (h : Small p) : K.real p ≤ 1e-20 := by
  ferry []
  exact h.2

lemma hoist_bound (h : Small p) (w : Copy) (a : K) :
    |hoist (K.real p) w a| ≤ 1e-6*K.real p := by
  ferry [a] via [hoist_read]
  · intro a
    have f (x y : ℝ) : |Ops.rise x - Ops.rise y| ≤ 1 :=
      show |smoothTransition x - smoothTransition y| ≤ _ by
      rlinear [smoothTransition.nonneg x, smoothTransition.nonneg y,
        smoothTransition.le_one x, smoothTransition.le_one y]
    unfold hoist
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (f _ _)).trans ?_
    have : |(w.sign : ℝ)| = 1 := by unfold Copy.sign; split <;> norm_num
    rw [abs_mul, abs_mul, this, abs_of_pos (by norm_num : (0:ℝ)<6600), one_mul]
    change 6600 * |√p * p| ≤ _
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg p) h.1.le)]
    karith [(tiny h).1 * h.1.le, h.1]
  · exact (cast_pos h).ne'

lemma cap (h : Small p) (a x y t s : K) :
    a ∈ Ioo (-K.real p) (2*K.real p) →
    |x - a.cos*t.cos| < (1e-6*K.real p)^2 →
    |y - a.cos*s.cos| < (1e-6*K.real p)^2 →
    |t| < 1.16 → |s| < 1.16 → (|s| < |t| ∨ |s| < 1e-5*K.real p) →
    (1-y^2).sqrt/K.real p ≤ (1-x^2).sqrt/K.real p + 0.0005 := by
  ferry [a, x, y, t, s]
  · exact fun _ _ _ _ _ l => cap_real h (Ioo_subset_Icc_self l)
  all_goals exact (cast_pos h).ne'

end

section
open Ultra ZoomCalc Set Bridge Aster

section
variable [Zoom] {p : ℝ}

lemma framing (h : Small p) {w : Copy} {a t R z : K}
    (hw : Window (K.real p) w a t R z) :
    (0.39 ≤ z ∧ 0.4 ≤ crownYK z ∧ R ∈ Icc 0.109 0.221) ∧
    (1.13 ≤ |t| → crownYK z ≤ 0.45 ∧ R ≤ Aster.top z - 0.0001) ∧
    (|R - Aster.top z| ≤ (K.real p)^3 → Meets p w a t (crownYK z)) := by
  have pos := cast_pos h
  obtain ⟨k, l, c, r⟩ := hw
  have u : a ∈ Ioo (-K.real p) (2*K.real p) := ⟨by karith [k.1, pos], by karith [k.2, pos]⟩
  have b : |t| ≤ 100 := by karith [l]
  have v : |t| < 1.16 := by karith [l]
  have m : (K.real p)^3 < 5*K.real p := by karith [pos, small_cube h]
  unfold Aster.top
  obtain ⟨f, d, e, o, n, j⟩ := crossing h w a t R z b u v (r.trans_lt m) (c.trans_lt m)
  refine ⟨⟨by karith [d], by karith [e], by karith [f.1], by karith [f.2]⟩,
    fun s => ?_, fun g => ?_⟩
  · have x := o (by karith [s])
    exact ⟨by karith [x], by karith [n (by karith [x])]⟩
  obtain ⟨y, x, split⟩ := j (g.trans_lt (by karith [m, pos]))
  obtain ⟨A, B, S⟩ := (rates h w a t b u v).2 ⟨by karith [x.1], by karith [x.2]⟩
  have turn (G : K) (cmp : Comparison (K.real p) a t (crownYK z) G) :
      Turnout (K.real p) w a t (crownYK z) G := by
    refine ⟨⟨by karith [y.1], by karith [y.2]⟩, ⟨by karith [x.1], by karith [x.2]⟩,
      A, ⟨B, by karith [S]⟩, cmp.1, fun i => ?_, fun i => ?_⟩
    · obtain ⟨q, f⟩ := cmp.2.1 (by karith [i, pos])
      exact ⟨q, by karith [f, pos]⟩
    · obtain ⟨q, f⟩ := cmp.2.2 (by karith [i, pos])
      exact ⟨q, pos.trans_le f⟩
  rcases split with q|q
  · exact ⟨_, .inl rfl, turn _ q⟩
  · exact ⟨_, .inr rfl, turn _ q⟩

theorem scene (h : Small p) : Scene p where
  hush {z} l := by
    unfold Aster.top
    karith [(roof_bounds h z).1 (by karith [l])]
  defeat {z} l := by
    have hp := cast_pos h
    unfold Aster.top
    karith [(roof_bounds h z).2 (by karith [l, hp]), hp]
  latitude l := latitude _ (by karith [l])
  aisle r := (framing h r).1
  landing r := (framing h r).2.1
  meets r := (framing h r).2.2

end

theorem asterism : Asterism where
  small := ⟨1e-20, by norm_num, fun p u => scene ⟨p, u⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Splitters.asterism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Splitters
