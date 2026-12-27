module

public import OAI.NumberTheory.BirchSwinnertonDyer.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

/-! # Busemann differences in CAT(0) spaces

Sign through the limit of
`(dist x (D.flow o t) ^ 2 - t ^ 2 * D.speed ^ 2) / (2*t)`.
In particular this function is geodesically convex (not concave).
-/

variable {X : Type*} [MetricSpace X] [CAT0 X]

/-- Four point convexity. -/
theorem quad_mix {t : ℝ} (ht : t ∈ Icc 0 1) (a b x y : X) :
    dist (mix t a x) (mix t b y)^2 ≤
      (1-t)^2 * dist a b ^ 2 + t^2 * dist x y ^ 2 -
      t*(1-t)*(dist a x ^ 2 - dist b x ^ 2 - dist a y ^ 2 + dist b y ^ 2) := by
  refine (dist_mix_sq_le ht ..).trans ?_
  rw [dist_comm _ b, dist_comm _ y]
  refine (sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht b a x) (in_flip ht).1)
    (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht y a x) ht.1)) _).trans ?_
  rw [dist_comm b a, dist_comm y a, dist_comm y x]
  exact le_of_eq (by ring)

theorem quad (a b x y : X) :
    dist a x ^ 2 - dist b x ^ 2 - dist a y ^ 2 + dist b y ^ 2 ≤
      2 * dist a b * dist x y := by
  by_cases hab : a = b
  · simp [hab]
  by_cases hxy : x = y
  · rw [hxy, dist_self]
    exact le_of_eq (by ring)
  have hp := dist_pos.mpr hab
  have hq := dist_pos.mpr hxy
  let t := dist a b / (dist a b + dist x y)
  have ht0 : 0 < t := div_pos hp (add_pos hp hq)
  have ht1 : t < 1 := (div_lt_one (add_pos hp hq)).mpr (lt_add_of_pos_right _ hq)
  have h := quad_mix ⟨ht0.le,ht1.le⟩ a b x y
  have h := sub_nonneg.mp ((sq_nonneg _).trans h)
  apply le_of_mul_le_mul_right ?_ (mul_pos ht0 (sub_pos.mpr ht1))
  rw [mul_comm]
  refine h.trans (le_of_eq ?_)
  dsimp [t]
  have := add_pos hp hq
  field_simp
  ring

theorem quad_abs (a b x y : X) :
    |dist a x ^ 2 - dist b x ^ 2 - dist a y ^ 2 + dist b y ^ 2| ≤
      2 * dist a b * dist x y := by
  refine abs_le.mpr ⟨?_, quad ..⟩
  rw [dist_comm x y]
  linarith only [quad a b y x]

namespace Direction

variable (D E : Direction X) {s t : ℝ}

/-- Quadratic proxy. -/
def q (o x : X) (t : ℝ) : ℝ :=
  (dist x (D.flow o t) ^ 2 - t ^ 2 * D.speed ^ 2) / (2*t)

/-- Busemann difference, normalized at `o`. -/
def bus (o x : X) : ℝ := limUnder atTop (D.q o x)

omit [CAT0 X] in
theorem q_anti (o x : X) (hs : 0 < s) (ht : s ≤ t) :
    D.q o x t ≤ D.q o x s := by
  have hp : 0 < t := hs.trans_le ht
  have h := dist_triangle x (D.flow o s) (D.flow o t)
  rw [D.ray o hs.le hp.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)] at h
  rw [q, q, div_le_div_iff₀ (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hs)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) hs.le,
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (dist x (D.flow o s) - s*D.speed))]

omit [CAT0 X] in
theorem q_lb (o x : X) (ht : 0 < t) :
    -D.speed * dist o x ≤ D.q o x t := by
  have : Nonempty X := ⟨o⟩
  rw [q, le_div_iff₀ (mul_pos (by norm_num) ht)]
  have h := dist_triangle o x (D.flow o t)
  rw [D.dist_flow o ht.le] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ht.le D.speed_nonneg),
    sq_nonneg (dist x (D.flow o t) - t*D.speed)]

omit [CAT0 X] in
theorem q_lim (o x : X) :
    Tendsto (D.q o x) atTop (𝓝 (D.bus o x)) := by
  obtain ⟨a,ha⟩ := convergence_mono (f:=fun t => -D.q o x t)
    (fun _ hs _ ht => neg_le_neg (D.q_anti _ _ hs ht)) (fun _ ht => neg_le_neg (D.q_lb _ _ ht))
  have h : Tendsto (D.q o x) atTop (𝓝 (-a)) := by simpa using ha.neg
  rwa [bus, h.limUnder_eq]

omit [CAT0 X] in
theorem bus_le_q (o x : X) (ht : 0 < t) : D.bus o x ≤ D.q o x t := by
  apply le_of_tendsto (D.q_lim o x)
  filter_upwards [eventually_ge_atTop t] with u hu using D.q_anti o x ht hu

omit [CAT0 X] in
@[simp] theorem bus_self (x : X) : D.bus x x = 0 := by
  apply tendsto_nhds_unique (D.q_lim x x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [q, D.dist_flow _ ht, mul_pow, sub_self, zero_div]


theorem prox (o x : X) (hs : 0 ≤ s) :
    dist x (D.flow o s) ^ 2 ≤ dist x o ^ 2 + 2*s*D.bus o x + s^2 * D.speed^2 := by
  refine ge_of_tendsto ((((D.q_lim o x).const_mul (2*s)).const_add _).add_const _) ?_
  filter_upwards [eventually_gt_atTop s] with t h
  have ht := hs.trans_lt h
  refine ((D.flow_radial_div o hs h.le).dist_sq_le (in_div hs h.le) x).trans ?_
  rw [D.dist_flow o ht.le]
  calc
    _ = dist x o^2 + 2*s*D.q o x t + s^2 * D.speed^2 - s/t * dist x o^2 := by
      unfold q
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (div_nonneg hs ht.le) (sq_nonneg _))

theorem q_le (o x : X) (ht : 0 < t) :
    D.q o x t ≤ D.bus o x + dist x o ^ 2 / (2*t) := by
  have h2 : 0 < 2*t := by linarith
  rw [q, div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  linarith only [D.prox o x ht.le]

theorem bus_mix (o x y : X) (hs : s ∈ Icc 0 1) :
    D.bus o (mix s x y) ≤ (1-s)*D.bus o x + s*D.bus o y := by
  apply le_of_tendsto_of_tendsto (D.q_lim ..)
    (((D.q_lim o x).const_mul (1-s)).add ((D.q_lim o y).const_mul s))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  unfold q
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) ht)
  rw [dist_comm _ (D.flow o t), dist_comm x, dist_comm y]
  linarith only [dist_mix_sq_le hs (D.flow o t) x y,
    mul_nonneg (in_mul hs (in_flip hs)).1 (sq_nonneg (dist x y))]


theorem bus_mixed [Nonempty X] (o p x y : X) :
    |(D.bus o x - D.bus o y) - (E.bus p x - E.bus p y)| ≤ dist x y * dist D E := by
  apply le_of_tendsto_of_tendsto
    (((D.q_lim o x).sub (D.q_lim o y)).sub ((E.q_lim p x).sub (E.q_lim p y))).abs
    ((dist_lim D E o p).const_mul (dist x y))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold q
  have h2 : 0 < 2*t := by linarith
  rw [← sub_div, ← sub_div, ← sub_div,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    sub_sub_eq_add_sub, add_sub_right_comm, abs_div, abs_of_pos h2]
  refine (div_le_div_of_nonneg_right (quad_abs x y (D.flow o t) (E.flow p t)) h2.le).trans ?_
  exact le_of_eq (by field_simp)

theorem bus_sub (o x y : X) :
    D.bus o x - D.bus o y = D.bus y x := by
  have : Nonempty X := ⟨o⟩
  simpa [sub_eq_zero] using bus_mixed D D o y x y

theorem bus_add (o x y : X) :
    D.bus o x + D.bus x y = D.bus o y := by
  rw [← D.bus_sub o y x]
  ring

theorem bus_swap (x y : X) : D.bus x y = -D.bus y x := by
  linarith only [D.bus_add x y x, D.bus_self x]

theorem bus_abs (x y : X) :
    |D.bus x y| ≤ D.speed * dist x y := by
  have hl (a b : X) : -(D.speed * dist a b) ≤ D.bus a b := by
    rw [← neg_mul]
    apply ge_of_tendsto (D.q_lim a b)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using D.q_lb a b ht
  refine abs_le.mpr ⟨hl .., ?_⟩
  rw [bus_swap, dist_comm]
  linarith only [hl y x]

@[simp] theorem zero_bus (x y : X) : (0 : Direction X).bus x y = 0 := by
  simpa using (0 : Direction X).bus_abs x y

theorem bus_diff [Nonempty X] (x y : X) :
    |D.bus x y - E.bus x y| ≤ dist D E * dist x y := by
  rw [mul_comm, dist_comm x y]
  simpa using bus_mixed D E x x y x

theorem bus_lipschitz (o x y : X) :
    |D.bus o x - D.bus o y| ≤ D.speed * dist x y := by
  rw [bus_sub, dist_comm]
  exact D.bus_abs ..

omit [CAT0 X] in
theorem bus_flow_self (x : X) (hs : 0 ≤ s) :
    D.bus x (D.flow x s) = -(s * D.speed^2) := by
  apply tendsto_nhds_unique (D.q_lim ..)
  have h0 : Tendsto (fun t => (s^2 * D.speed^2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := h0.const_add (-(s * D.speed^2))
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [q, D.ray x hs ht.le, mul_pow, sq_abs]
  field_simp
  ring

theorem bus_flow (o x : X) (hs : 0 ≤ s) :
    D.bus o (D.flow x s) = D.bus o x - s * D.speed^2 := by
  rw [← D.bus_add o x, D.bus_flow_self x hs, sub_eq_add_neg]

theorem bus_change [Nonempty X] (x y z w : X) :
    |D.bus x y - E.bus z w| ≤
      dist D E * dist x y + E.speed * dist x z + E.speed * dist y w := by
  rw [add_assoc]
  refine (abs_sub_le ..).trans (add_le_add (bus_diff D E x y) ?_)
  refine (abs_sub_le ..).trans (add_le_add ?_ (E.bus_lipschitz z y w))
  rw [E.bus_swap x y, E.bus_swap z y, neg_sub_neg, abs_sub_comm]
  apply E.bus_lipschitz

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.directionBus [Nonempty X] {ι : Type*} {l : Filter ι}
    {d : ι → Direction X} {f g : ι → X} {D : Direction X} {x y : X}
    (hd : Tendsto d l (𝓝 D)) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => (d i).bus (f i) (g i)) l (𝓝 (D.bus x y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := (((hd.dist (tendsto_const_nhds (x:=D))).mul (hf.dist hg)).add
    ((hf.dist (tendsto_const_nhds (x:=x))).const_mul D.speed)).add
    ((hg.dist (tendsto_const_nhds (x:=y))).const_mul D.speed)
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) (fun _ => bus_change ..)

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.directionBus [Nonempty X]
    {ι : Type*} [TopologicalSpace ι]
    {d : ι → Direction X} {f g : ι → X}
    (hd : Continuous d) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => (d i).bus (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    (hd.tendsto i).directionBus (hf.tendsto i) (hg.tendsto i)

omit [CAT0 X]
variable {ι : Type*} {l : Filter ι}
  {Y : ι → Type*} [∀ i, MetricSpace (Y i)] [∀ i, CAT0 (Y i)]
  (o x : X) {d : ∀ i, Direction (Y i)} {a b : ∀ i, Y i}

/-- Busemann differences commute with pointed limits, allowing space and time rescaling. -/
theorem bus_zoom_lim {c k : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i)
    (hs : Tendsto (fun i => c i * (k i * (d i).speed)) l (𝓝 D.speed))
    (hd : ∀ t ≥ 0, Tendsto (fun i => c i * dist (b i) ((d i).flow (a i) (k i * t))) l
      (𝓝 (dist x (D.flow o t)))) :
    Tendsto (fun i => (c i^2 * k i) * (d i).bus (a i) (b i)) l (𝓝 (D.bus o x)) := by
  have hq (t : ℝ) (ht : 0 < t) :
      Tendsto (fun i => (c i^2 * k i) * (d i).q (a i) (b i) (k i * t)) l
        (𝓝 (D.q o x t)) := by
    apply ((((hd t ht.le).pow 2).sub ((hs.pow 2).const_mul (t^2))).div_const (2*t)).congr'
    filter_upwards [hk] with i hi
    unfold q
    field_simp
  have hl : Tendsto (fun t => D.q o x t - dist x o^2 / (2*t)) atTop (𝓝 (D.bus o x)) := by
    have h0 : Tendsto (fun t => dist x o^2 / (2*t)) atTop (𝓝 0) := by
      simp only [← div_div]
      exact tendsto_const_nhds.div_atTop tendsto_id
    simpa using (D.q_lim o x).sub h0
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨t,ht,hz⟩ := ((eventually_gt_atTop (0:ℝ)).and ((tendsto_order.mp hl).1 z hz)).exists
    have h0 := hd 0 le_rfl
    simp only [mul_zero, flow_zero] at h0
    have h := (tendsto_order.mp ((hq t ht).sub ((h0.pow 2).div_const (2*t)))).1 z hz
    filter_upwards [hk,h] with i hi h
    refine h.trans_le ?_
    rw [show (c i * dist (b i) (a i))^2 / (2*t) =
        (c i^2 * k i) * (dist (b i) (a i)^2 / (2 * (k i * t))) by field_simp,
      ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr ((d i).q_le _ _ (mul_pos hi ht))) (mul_nonneg (sq_nonneg _) hi.le)
  · intro z hz
    obtain ⟨t,ht,hz⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((tendsto_order.mp (D.q_lim o x)).2 z hz)).exists
    filter_upwards [hk, (tendsto_order.mp (hq t ht)).2 z hz] with i hi h
    exact (mul_le_mul_of_nonneg_left ((d i).bus_le_q _ _ (mul_pos hi ht))
      (mul_nonneg (sq_nonneg _) hi.le)).trans_lt h

theorem bus_lim
    (hs : Tendsto (fun i => (d i).speed) l (𝓝 D.speed))
    (hd : ∀ t ≥ 0, Tendsto (fun i => dist (b i) ((d i).flow (a i) t)) l
      (𝓝 (dist x (D.flow o t)))) :
    Tendsto (fun i => (d i).bus (a i) (b i)) l (𝓝 (D.bus o x)) := by
  simpa using D.bus_zoom_lim (l:=l) (d:=d) (a:=a) (b:=b) o x
    (c:=fun _ => 1) (k:=fun _ => 1) (by simp) (by simpa) (by simpa)

end Direction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
