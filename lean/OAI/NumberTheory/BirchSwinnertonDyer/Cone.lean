module

public import OAI.NumberTheory.BirchSwinnertonDyer.Bus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Group.ContinuousDiv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

/-! # CAT(0) metric cones

Use `[MetricSpace X] [CAT0 X] [Zero X] [IsCone X]`.
`scale t x` clips t to be nonnegative. `pair` and `plus` as in H.
Use `dist 0 x` for radius. We derive Euclidean rules directly from squared distance
comparison; no angle API needed.
-/

variable {X : Type*} [MetricSpace X] [Zero X]

def pair (x y : X) : ℝ :=
  (dist 0 x ^ 2 + dist 0 y ^ 2 - dist x y ^ 2) / 2

theorem dist_sq_pair (x y : X) :
    dist x y ^ 2 = dist 0 x ^ 2 + dist 0 y ^ 2 - 2 * pair x y := by
  unfold pair
  ring

theorem pair_comm (x y : X) : pair x y = pair y x := by
  unfold pair
  rw [dist_comm x, add_comm]

@[simp] theorem pair_self (x : X) : pair x x = dist 0 x ^ 2 := by
  rw [pair, dist_self]
  ring

@[simp] theorem pair_zero_left (x : X) : pair 0 x = 0 := by simp [pair]
@[simp] theorem pair_zero_right (x : X) : pair x 0 = 0 := by rw [pair_comm]; simp

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catPair {ι : Type*} {l : Filter ι}
    {f g : ι → X} {x y : X} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair x y)) :=
  ((((tendsto_const_nhds.dist hf).pow 2).add ((tendsto_const_nhds.dist hg).pow 2)).sub
    ((hf.dist hg).pow 2)).div_const _

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catPair {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => pair (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).catPair (hg.tendsto i)

structure Dilations (f : ℝ → X → X) : Prop where
  zero (x : X) : f 0 x = 0
  one (x : X) : f 1 x = x
  ray (x : X) : Ray (fun t => f t x) (dist 0 x)
  dist_eq {t : ℝ} : 0 ≤ t → ∀ x y, dist (f t x) (f t y) = t * dist x y

class IsCone (X : Type*) [MetricSpace X] [CAT0 X] [Zero X] : Prop where
  exists_dilations : ∃ f : ℝ → X → X, Dilations f

variable [CAT0 X]

theorem pair_quad (x y z w : X) :
    |pair x z - pair x w - pair y z + pair y w| ≤ dist x y * dist z w := by
  unfold pair
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (quad_abs x y z w)).1,
    (abs_le.mp (quad_abs x y z w)).2]

theorem pair_lipschitz (x y z : X) :
    |pair x y - pair x z| ≤ dist 0 x * dist y z := by
  rw [dist_comm 0]
  simpa using pair_quad x 0 y z

theorem pair_abs (x y : X) : |pair x y| ≤ dist 0 x * dist 0 y := by
  rw [dist_comm 0 y]
  simpa using pair_lipschitz x y 0

variable [IsCone X] {s t : ℝ}

def scale (t : ℝ) (x : X) : X :=
  (IsCone.exists_dilations (X:=X)).choose (max t 0) x

theorem dilations_scale : Dilations (scale (X:=X)) := by
  have h := (IsCone.exists_dilations (X:=X)).choose_spec
  unfold scale
  constructor
  · simpa using h.zero
  · simpa using h.one
  · intro x s t hs ht
    simp only [max_eq_left hs, max_eq_left ht]
    exact h.ray x hs ht
  · intro t ht x y
    rw [max_eq_left ht, h.dist_eq ht]

@[simp] theorem scale_max (t : ℝ) (x : X) : scale (max t 0) x = scale t x := by
  simp [scale]

@[simp] theorem scale_zero (x : X) : scale 0 x = 0 := dilations_scale.zero _
@[simp] theorem scale_one (x : X) : scale 1 x = x := dilations_scale.one _

theorem scale_nonpos (ht : t ≤ 0) (x : X) : scale t x = 0 := by
  rw [← scale_max, max_eq_right ht, scale_zero]

theorem ray_scale (x : X) : Ray (fun t => scale t x) (dist 0 x) := dilations_scale.ray _

theorem dist_scale_scale (ht : 0 ≤ t) (x y : X) :
    dist (scale t x) (scale t y) = t * dist x y :=
  dilations_scale.dist_eq ht ..

theorem dist_zero_scale (ht : 0 ≤ t) (x : X) :
    dist 0 (scale t x) = t * dist 0 x := by
  simpa using (ray_scale x).dist_zero ht

@[simp] theorem scale_zero_right (t : ℝ) : scale t (0 : X) = 0 := by
  simpa [eq_comm] using dist_zero_scale (le_max_right t 0) (0 : X)

theorem scale_injective (ht : 0 < t) : Function.Injective (scale t : X → X) := by
  intro x y h
  have g := dist_scale_scale ht.le x y
  rw [h, dist_self] at g
  exact dist_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left ht.ne')

theorem mix_zero_eq_scale (ht : t ∈ Icc 0 1) (x : X) :
    mix t 0 x = scale t x := by
  simpa using ((ray_scale x).radial ht zero_le_one).eq_mix ht |>.symm

theorem scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    scale s (scale t x) = scale (s*t) x := by
  have small {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : 0 ≤ u) (x : X) :
      scale r (scale u x) = scale (r*u) x := by
    simpa [mix_zero_eq_scale hr] using (((ray_scale x).radial hr hu).eq_mix hr).symm
  rcases le_total s 1 with h|h
  · exact small ⟨hs,h⟩ ht x
  have hp : 0 < s := zero_lt_one.trans_le h
  have hi : s⁻¹ ∈ Icc 0 1 := ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ h⟩
  apply scale_injective (inv_pos.mpr hp)
  rw [small hi hs, small hi (mul_nonneg hs ht), inv_mul_cancel_left₀ hp.ne',
    inv_mul_cancel₀ hp.ne', scale_one]

theorem Ray.eq_scale {p : ℝ} {v : ℝ → X} (hv : Ray v p) (h0 : v 0 = 0)
    (ht : 0 ≤ t) : v t = scale t (v 1) := by
  have small {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : 0 ≤ u) :
      v (r*u) = scale r (v u) := by
    rw [(hv.radial hr hu).eq_mix hr, h0, mix_zero_eq_scale hr]
  rcases le_total t 1 with h|h
  · simpa using small ⟨ht,h⟩ zero_le_one
  have hp := zero_lt_one.trans_le h
  have he := small (in_div zero_le_one h) ht
  rw [div_mul_cancel₀ _ hp.ne'] at he
  rw [he, scale_scale ht (in_div zero_le_one h).1,
    mul_one_div, div_self hp.ne', scale_one]

theorem Dilations.eq_scale {f : ℝ → X → X} (hf : Dilations f)
    (ht : 0 ≤ t) (x : X) : f t x = scale t x := by
  simpa [hf.one] using (hf.ray x).eq_scale (hf.zero x) ht

theorem scale_mix (s t : ℝ) (x y : X) :
    scale s (mix t x y) = mix t (scale s x) (scale s y) := by
  rcases le_total s 0 with h|h
  · simp [scale_nonpos h]
  refine IsMix.unique ⟨?_,?_⟩ (clip_mem t) (isMix_mix_clip ..)
  · rw [dist_scale_scale h, dist_scale_scale h, (isMix_mix_clip ..).left,
      mul_left_comm]
  · rw [dist_scale_scale h, dist_scale_scale h, (isMix_mix_clip ..).right,
      mul_left_comm]

theorem scale_mid (s : ℝ) (x y : X) :
    scale s (mid x y) = mid (scale s x) (scale s y) := scale_mix ..

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catScale {ι : Type*} {l : Filter ι}
    {f : ι → X} {r : ι → ℝ} {x : X}
    (hr : Tendsto r l (𝓝 t)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => scale (r i) (f i)) l (𝓝 (scale t x)) := by
  have hm := hr.max (tendsto_const_nhds (x:=0))
  have hu := (hm.mul (hf.dist (tendsto_const_nhds (x:=x)))).add
    ((hm.sub_const (max t 0)).abs.mul_const (dist 0 x))
  simp only [dist_self, mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) ?_
  intro i
  dsimp only
  rw [← scale_max, ← scale_max t]
  refine (dist_triangle _ (scale (max (r i) 0) x) _).trans ?_
  rw [dist_scale_scale (le_max_right ..)]
  exact add_le_add le_rfl (ray_scale x (le_max_right ..) (le_max_right ..)).le

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catScale {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {r : ι → ℝ} (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun i => scale (r i) (f i)) :=
  continuous_iff_continuousAt.mpr fun i => (hr.tendsto i).catScale (hf.tendsto i)

private theorem pair_scale_unit (ht : t ∈ Icc 0 1) (x y : X) :
    pair x (scale t y) = t * pair x y := by
  have lb (a b : X) : t * pair a b ≤ pair a (scale t b) := by
    have h := dist_mix_sq_le ht a 0 b
    rw [mix_zero_eq_scale ht, dist_comm a 0] at h
    unfold pair
    rw [dist_zero_scale ht.1]
    linarith only [h]
  rcases ht.1.eq_or_lt with he|hp
  · simp [← he]
  refine le_antisymm ?_ (lb x y)
  apply le_of_mul_le_mul_left _ hp
  rw [pair_comm]
  refine (lb ..).trans ?_
  rw [pair_comm]
  unfold pair
  rw [dist_zero_scale hp.le, dist_zero_scale hp.le, dist_scale_scale hp.le]
  exact le_of_eq (by ring)

theorem pair_scale_right (ht : 0 ≤ t) (x y : X) :
    pair x (scale t y) = t * pair x y := by
  rcases le_total t 1 with h|h
  · exact pair_scale_unit ⟨ht,h⟩ x y
  have hp := zero_lt_one.trans_le h
  have he := pair_scale_unit (in_div zero_le_one h) x (scale t y)
  rw [scale_scale (in_div zero_le_one h).1 ht, div_mul_cancel₀ _ hp.ne', scale_one] at he
  rw [he, ← mul_assoc, mul_one_div, div_self hp.ne', one_mul]

theorem pair_scale_left (ht : 0 ≤ t) (x y : X) :
    pair (scale t x) y = t * pair x y := by
  rw [pair_comm, pair_scale_right ht, pair_comm]

theorem dist_scale_scale_sq (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) :
    dist (scale s x) (scale t y)^2 =
      s^2 * dist 0 x ^2 + t^2 * dist 0 y ^2 - 2*s*t*pair x y := by
  rw [dist_sq_pair, dist_zero_scale hs, dist_zero_scale ht,
    pair_scale_left hs, pair_scale_right ht]
  ring

private theorem dist_double (x y : X) :
    dist (scale 2 x) y ^ 2 = 2 * dist x y ^ 2 + 2 * dist 0 x ^ 2 - dist 0 y ^ 2 := by
  rw [dist_sq_pair, dist_zero_scale (by norm_num), pair_scale_left (by norm_num)]
  unfold pair
  ring

theorem dist_zero_mix_sq (ht : t ∈ Icc 0 1) (x y : X) :
    dist 0 (mix t x y) ^ 2 =
      (1-t)*dist 0 x ^ 2 + t*dist 0 y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  refine (dist_mix_sq_le ht ..).antisymm ?_
  have h := dist_mix_sq_le ht (scale 2 (mix t x y)) x y
  rw [dist_double, dist_double, dist_double, dist_self, dist_comm _ x,
    dist_mix_left ht, dist_mix_right ht] at h
  linarith only [h]

theorem pair_mix (ht : t ∈ Icc 0 1) (z x y : X) :
    (1-t)*pair z x + t*pair z y ≤ pair z (mix t x y) := by
  unfold pair
  rw [dist_zero_mix_sq ht]
  linarith only [dist_mix_sq_le ht z x y]

theorem pair_mix_mix (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (x y : X) :
    pair (mix s x y) (mix t x y) =
      (1-s)*(1-t)*dist 0 x ^ 2 + s*t*dist 0 y ^ 2 + ((1-s)*t + s*(1-t))*pair x y := by
  unfold pair
  rw [dist_zero_mix_sq hs, dist_zero_mix_sq ht, dist_mix_mix hs ht, mul_pow, sq_abs]
  ring

def plus (x y : X) : X := scale 2 (mid x y)

theorem plus_comm (x y : X) : plus x y = plus y x := by rw [plus, plus, mid_comm]

@[simp] theorem plus_self (x : X) : plus x x = scale 2 x := by simp [plus]

@[simp] theorem plus_zero_left (x : X) : plus 0 x = x := by
  rw [plus, mid, mix_zero_eq_scale in_half,
    scale_scale (by norm_num) in_half.1]
  norm_num

@[simp] theorem plus_zero_right (x : X) : plus x 0 = x := by rw [plus_comm]; simp

theorem scale_plus (t : ℝ) (x y : X) :
    scale t (plus x y) = plus (scale t x) (scale t y) := by
  rcases le_total 0 t with h|h
  · rw [plus, plus, ← scale_mid, scale_scale h (by norm_num),
      scale_scale (by norm_num) h, mul_comm]
  simp [scale_nonpos h]

theorem dist_plus_plus_le (x y x' y' : X) :
    dist (plus x y) (plus x' y') ≤ dist x x' + dist y y' := by
  rw [plus, plus, dist_scale_scale (by norm_num)]
  linarith only [dist_mid_mid_le x y x' y']

theorem pair_plus (z x y : X) : pair z x + pair z y ≤ pair z (plus x y) := by
  rw [plus, pair_scale_right (by norm_num), mid]
  linarith only [pair_mix in_half z x y]

theorem dist_zero_plus_sq (x y : X) :
    dist 0 (plus x y)^2 = dist 0 x^2 + dist 0 y^2 + 2*pair x y := by
  rw [plus, dist_zero_scale (by norm_num), mul_pow, mid, dist_zero_mix_sq in_half, pair]
  ring

theorem scale_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    scale (s+t) x = plus (scale s x) (scale t x) := by
  let u := (s+t)/2
  have hu : 0 ≤ u := div_nonneg (add_nonneg hs ht) (by norm_num)
  have hm : scale u x = mix (1/2) (scale s x) (scale t x) := by
    refine IsMix.eq_mix ⟨?_,?_⟩ in_half
    · rw [ray_scale x hs hu, ray_scale x hs ht,
        show s-u = (s-t)/2 by unfold u; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact le_of_eq (by ring)
    · rw [ray_scale x hu ht, ray_scale x hs ht,
        show u-t = (s-t)/2 by unfold u; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact le_of_eq (by ring)
  rw [plus, mid, ← hm, scale_scale (by norm_num) hu, show 2*u=s+t by unfold u; ring]

theorem mix_eq_plus (ht : t ∈ Icc 0 1) (x y : X) :
    mix t x y = plus (scale (1-t) x) (scale t y) := by
  refine (IsMix.eq_mix ⟨?_,?_⟩ ht).symm
  · have h := dist_plus_plus_le (scale (1-t) x) (scale t x) (scale (1-t) x) (scale t y)
    rwa [← scale_add (in_flip ht).1 ht.1, sub_add_cancel, scale_one, dist_self, zero_add,
      dist_scale_scale ht.1] at h
  · have h := dist_plus_plus_le (scale (1-t) x) (scale t y) (scale (1-t) y) (scale t y)
    rwa [← scale_add (in_flip ht).1 ht.1, sub_add_cancel, scale_one, dist_self, add_zero,
      dist_scale_scale (in_flip ht).1] at h

/-- Nonnegative linear combinations are multiples of points on the segment. -/
theorem plus_eq_scale_mix (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ r ∈ Icc (0:ℝ) 1, (s+t)*(1-r)=s ∧ (s+t)*r=t ∧
      ∀ x y : X, plus (scale s x) (scale t y) = scale (s+t) (mix r x y) := by
  let r := t/(s+t)
  have hr := in_div ht (le_add_of_nonneg_left hs)
  have hrt : (s+t)*r=t := by
    rcases (add_nonneg hs ht).eq_or_lt with h|h
    · rw [← h, zero_mul]; linarith
    · exact mul_div_cancel₀ _ h.ne'
  have hrs : (s+t)*(1-r)=s := by linarith
  refine ⟨r,hr,hrs,hrt, fun x y => ?_⟩
  rw [mix_eq_plus hr, scale_plus, scale_scale (add_nonneg hs ht) (in_flip hr).1,
    scale_scale (add_nonneg hs ht) hr.1, hrs, hrt]

/-- Euclidean rule on a sector. -/
theorem pair_sector {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (x y : X) :
    pair (plus (scale a x) (scale b y)) (plus (scale c x) (scale d y)) =
      a*c*dist 0 x ^ 2 + b*d*dist 0 y ^ 2 + (a*d+b*c)*pair x y := by
  obtain ⟨s,hs,hsa,hsb,hs'⟩ := plus_eq_scale_mix (X:=X) ha hb
  obtain ⟨t,ht,htc,htd,ht'⟩ := plus_eq_scale_mix (X:=X) hc hd
  rw [hs', ht', pair_scale_left (add_nonneg ha hb), pair_scale_right (add_nonneg hc hd),
    pair_mix_mix hs ht]
  calc
    _ = ((a+b)*(1-s))*((c+d)*(1-t))*dist 0 x ^ 2 + ((a+b)*s)*((c+d)*t)*dist 0 y ^ 2 +
        (((a+b)*(1-s))*((c+d)*t) + ((a+b)*s)*((c+d)*(1-t)))*pair x y := by ring
    _ = _ := by rw [hsa,hsb,htc,htd]

theorem dist_sector_sq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (x y : X) :
    dist (plus (scale a x) (scale b y)) (plus (scale c x) (scale d y)) ^ 2 =
      (a-c)^2 * dist 0 x ^ 2 + (b-d)^2 * dist 0 y ^ 2 + 2*(a-c)*(b-d)*pair x y := by
  rw [dist_sq_pair, ← pair_self, ← pair_self,
    pair_sector ha hb ha hb, pair_sector hc hd hc hd, pair_sector ha hb hc hd]
  ring

theorem ray_plus_scale (x y : X) :
    Ray (fun t => plus x (scale t y)) (dist 0 y) := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs]
  simpa using dist_sector_sq zero_le_one hs zero_le_one ht x y

@[simp] theorem dist_plus (x y : X) : dist x (plus x y) = dist 0 y := by
  simpa using (ray_plus_scale x y).dist_one

theorem pair_plus_same (x y : X) :
    pair x (plus x y) = dist 0 x ^ 2 + pair x y := by
  rw [pair, dist_zero_plus_sq, dist_plus]
  ring

def asDir (y : X) : Direction X where
  flow x t := plus x (scale t y)
  speed := dist 0 y
  ray x := ray_plus_scale x y
  start x t ht := by simp [scale_nonpos ht]
  short a b t := by simpa using dist_plus_plus_le a (scale t y) b (scale t y)

@[simp] theorem asDir_flow (y x : X) (t : ℝ) :
    (asDir y).flow x t = plus x (scale t y) := rfl

@[simp] theorem asDir_speed (y : X) : (asDir y).speed = dist 0 y := rfl

@[simp] theorem dist_asDir (x y : X) : dist (asDir x) (asDir y) = dist x y := by
  apply tendsto_nhds_unique (Direction.dist_lim _ _ 0 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [dist_scale_scale ht.le, mul_div_cancel_left₀ _ ht.ne']

@[simp] theorem asDir_zero : asDir (0 : X) = 0 := by
  rw [← Direction.speed_eq_zero]
  simp

@[simp] theorem asDir_bus (x y : X) : (asDir y).bus 0 x = -pair x y := by
  apply tendsto_nhds_unique ((asDir y).q_lim ..)
  have h : Tendsto (fun t => (dist 0 x^2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := h.const_add (-pair x y)
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Direction.q, asDir_flow, plus_zero_left, asDir_speed, dist_sq_pair x,
    dist_zero_scale ht.le, pair_scale_right ht.le]
  field_simp
  ring

def Direction.point (D : Direction X) : X := D.flow 0 1

@[simp] theorem point_asDir (x : X) : (asDir x).point = x := by simp [Direction.point]

@[simp] theorem Direction.asDir_point (D : Direction X) : asDir D.point = D := by
  refine Direction.ext _ _ 0 fun t ht => ?_
  rw [asDir_flow, plus_zero_left]
  exact ((D.ray 0).eq_scale (D.flow_zero _) ht).symm

theorem Direction.flow_eq_plus (D : Direction X) (x : X) (t : ℝ) :
    D.flow x t = plus x (scale t D.point) := by
  rw [← asDir_flow, asDir_point]

theorem Direction.bus_eq_neg_pair (D : Direction X) (x : X) :
    D.bus 0 x = -pair x D.point := by
  rw [← asDir_bus, asDir_point]

@[simp] theorem Direction.dist_point (D E : Direction X) :
    dist D.point E.point = dist D E := by
  rw [← dist_asDir, asDir_point, asDir_point]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catPlus {ι : Type*} {l : Filter ι}
    {f g : ι → X} {x y : X} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => plus (f i) (g i)) l (𝓝 (plus x y)) :=
  tendsto_const_nhds.catScale (tendsto_const_nhds.catMix hf hg)

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catPlus {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => plus (f i) (g i)) :=
  continuous_const.catScale (hf.catMid hg)

@[fun_prop] theorem continuous_asDir : Continuous (asDir (X:=X)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa using (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x:=𝓝 x)))

omit [IsCone X] in
@[fun_prop] theorem Direction.continuous_point : Continuous (Direction.point (X:=X)) :=
  continuous_id'.directionFlow continuous_const continuous_const

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
