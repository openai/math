module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Low
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Choosing the transport paths

One ray (a path with conical thickening) per patch. We use smooth paths:
smooth the velocity rather than the path, so that the error near zero
is proportional to time.

For each patch the ray works for **all** starting points in W there.
This is where we use the translated clearance in the route hypothesis.
The patches are an ordinary lattice partition on scale a small constant
times θ, using stationarity to extend them in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real Ax Pump Set
open scoped Topology ContDiff unitInterval
open scoped FastInstances FastInstances.Normed

variable {h θ : ℝ} {W D : Set (V 4)}

private lemma approx {ζ : ℝ → V 4} (hd : ∀ t ∈ I, ContDiffAt ℝ 1 ζ t)
    (hζ : ζ 0 = 0) {e : ℝ} (he : 0 < e) :
    ∃ η, ContDiff ℝ ∞ η ∧ η 0 = 0 ∧
      ∀ t ∈ I, dist (deriv η t) (deriv ζ t) ≤ e ∧ dist (η t) (ζ t) ≤ e*t := by
  have c : Continuous fun t : I => deriv ζ t := by
    apply ContinuousOn.domRestrict (f := deriv ζ)
    exact fun t ht => (((hd t ht).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
  obtain ⟨v, dv, cv⟩ := ((CompactSpace.uniformContinuous_of_continuous c).comp
    (LipschitzWith.projIcc zero_le_one).uniformContinuous).exists_contDiff_dist_le he
  let η (t : ℝ) := ∫ s in 0..t, v s
  have d t : HasDerivAt η (v t) t := dv.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have d' : deriv η = v := funext fun t => (d t).deriv
  have z : η 0 = 0 := by simp [η]
  refine ⟨η, contDiff_infty_iff_deriv.mpr ⟨fun t => (d t).differentiableAt, d'.symm ▸ dv⟩, z, ?_⟩
  have b t (ht : t ∈ I) : dist (deriv η t) (deriv ζ t) ≤ e := by
    simpa [d', projIcc_of_mem _ ht] using (cv t).le
  intro t ht
  refine ⟨b t ht, ?_⟩
  have sd s (hs : s ∈ I) := (hd s hs).differentiableAt one_ne_zero
  have sv s := (d s).differentiableAt
  have hn s (hs : s ∈ I) : ‖deriv (η - ζ) s‖ ≤ e := by
    rw [deriv_sub (sv s) (sd s hs), ← dist_eq_norm]
    exact b s hs
  simpa [z, hζ, dist_eq_norm, abs_of_nonneg ht.1] using
    (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (sv s).sub (sd s hs)) hn unitInterval.zero_mem ht

namespace Track
open scoped RealLinear Ultra.Grow

abbrev Index := Fin 4 → ℕ

def count (θ : ℝ) := ⌈40 / θ + 2⌉₊

def coord (θ : ℝ) (i : Index) (x : V 4) : V 4 :=
  (10 / θ) • now x + (fun j => count θ - (i j : ℝ))

def wave (x : ℝ) := smoothTransition (x + 1) - smoothTransition x

def shape (x : V 4) := ∏ j, wave (x j)

def gate (θ : ℝ) (i : Index) (x : V 4) := shape (coord θ i x)

lemma shape_cd : ContDiff ℝ ∞ shape := by
  unfold shape wave
  fun_prop

lemma now_cd : ContDiff ℝ ∞ now := by
  simp only [show now = fun x => shiftT (-x 0) x from funext now_shift, shiftT_eq_add_smul]
  fun_prop

lemma coord_cd (θ i) : ContDiff ℝ ∞ (coord θ i) :=
  by unfold coord; have := now_cd; fun_prop

lemma gate_cd (θ i) : ContDiff ℝ ∞ (gate θ i) :=
  shape_cd.comp (coord_cd ..)

lemma gate_shift (θ i t x) : gate θ i (shiftT t x) = gate θ i x := by
  simp [gate, coord, now, sp_shiftT]

variable {x y : V 4} {i : Index}

lemma gate_support (hne : gate θ i x ≠ 0) : ‖coord θ i x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  unfold gate shape at hne
  have he : wave (coord θ i x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hne _ (Finset.mem_univ j)
  unfold wave at he
  rw [norm_eq_abs, abs_le]
  constructor
  · by_contra! h
    rw [smoothTransition.zero_of_nonpos,
      smoothTransition.zero_of_nonpos, sub_self] at he
    · exact he rfl
    all_goals rlinear [h]
  · by_contra! h
    rw [smoothTransition.one_of_one_le,
      smoothTransition.one_of_one_le, sub_self] at he
    · exact he rfl
    all_goals rlinear [h]

open Classical in
def net (θ : ℝ) (W : Set (V 4)) : Finset Index :=
  ((Fintype.piFinset fun _ => Finset.range (2 * count θ)).filter fun i =>
    ∃ x ∈ W, gate θ i x ≠ 0)

lemma card_net (θ W) : (net θ W).card ≤ (2 * count θ)^4 := by
  classical
  refine (Finset.card_filter_le ..).trans_eq ?_
  simp

private lemma sum_wave {x : ℝ} {N : ℕ} (hx : |x| + 1 ≤ N) :
    ∑ n ∈ Finset.range (2 * N), wave (x + (N - (n : ℝ))) = 1 := by
  let f (n : ℕ) := smoothTransition (x + (N - (n : ℝ)) + 1)
  have step (n : ℕ) : wave (x + (N - (n : ℝ))) = f n - f (n+1) := by
    unfold f wave
    rw [Nat.cast_add, Nat.cast_one, show x + (N - (n+1 : ℝ)) + 1 = x + (N - (n : ℝ)) by ring]
  simp_rw [step]
  rw [Finset.sum_range_sub']
  unfold f
  push_cast
  rw [smoothTransition.one_of_one_le, smoothTransition.zero_of_nonpos, sub_zero]
  all_goals rlinear [hx]

lemma gate_sum (hp : 0 < θ) (hb : Region W) (hx : x ∈ W) :
    ∑ i ∈ net θ W, gate θ i x = 1 := by
  classical
  unfold net
  rw [Finset.sum_subset (Finset.filter_subset ..)]
  swap
  · exact fun i hi hh => not_not.mp fun ne =>
      hh (Finset.mem_filter.mpr ⟨hi, x, hx, ne⟩)
  simp only [gate, shape, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_univ_sum _ (fun j (n : ℕ) => wave (10/θ * now x j + (count θ - (n : ℝ))))]
  refine Finset.prod_eq_one fun j _ => sum_wave ?_
  rw [abs_mul, abs_of_pos (show 0 < 10/θ by positivity)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (now x) j).trans ((norm_now x).trans (hb.radial x hx).2)) (by positivity)) 1).trans ?_
  refine le_trans ?_ (Nat.le_ceil (40 / θ + 2))
  ring_nf
  rlinear

lemma neighbors (hp : 0 < θ) (hx : ‖coord θ i x‖ ≤ 1) (hy : ‖coord θ i y‖ ≤ 1) :
    dist (now x) (now y) ≤ θ/4 := by
  have hm := (norm_sub_le ..).trans (add_le_add hx hy)
  rw [coord, coord, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, norm_of_nonneg
    (show 0 ≤ 10/θ by positivity), ← dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ hp] at hm
  rlinear [hp, hm]

def TrueTo (h θ : ℝ) (W D : Set (V 4)) (i : Index) (r : Ray 4) : Prop :=
  r.width = θ/4 ∧ ∃ x ∈ W, ‖coord θ i x‖ ≤ 1 ∧ ∃ ζ, Route h θ W D (now x) ζ ∧
    ∀ t ∈ I, ∀ z ∈ box 4,
      dist (r.vel t z) (deriv ζ t) ≤ θ/2 ∧ dist (r.shift t z) (ζ t) ≤ t * (θ/2)

instance : Nonempty (Ray 4) :=
  ⟨⟨fun _ => 0, contDiff_const, rfl, 1, zero_lt_one⟩⟩

def ray (h θ : ℝ) (W D : Set (V 4)) (i : Index) : Ray 4 :=
  Classical.epsilon (TrueTo h θ W D i)

variable {t : ℝ} {z : V 4}

lemma on_now (hb : Region W) (hx : x ∈ W) : now x ∈ W :=
  now_shift x ▸ hb.time _ hx

lemma ray_true (hb : Basin h θ W D) (hi : i ∈ net θ W) :
    TrueTo h θ W D i (ray h θ W D i) := by
  classical
  obtain ⟨x, hx, hi⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨ζ, hs⟩ := hb.route _ (on_now hb.toRegion hx)
  have hp := hb.clearance
  have he : 0 < θ/4 := by positivity
  obtain ⟨η, hd, h0, hc⟩ := approx hs.cd hs.start he
  refine Classical.epsilon_spec ⟨⟨η, hd, h0, _, he⟩, rfl, x, hx, gate_support hi, ζ, hs, ?_⟩
  intro t ht z hz
  have err (p q : V 4) (w : ℝ) (hw : 0 ≤ w) (hpq : dist p q ≤ w) :
      dist (p + w • z) q ≤ w + w := by
    refine (dist_triangle _ p _).trans (add_le_add ?_ hpq)
    rw [dist_self_add_left, norm_smul, norm_of_nonneg hw]
    exact mul_le_of_le_one_right hw (mem_closedBall_zero_iff.mp hz)
  constructor
  · exact (err _ _ _ he.le (hc t ht).1).trans_eq (by ring)
  · have hh := (hc t ht).2
    rw [mul_comm] at hh
    exact (err _ _ _ (mul_nonneg ht.1 he.le) hh).trans_eq (by ring)

private lemma now_add (hb : Region W) (hy : now x + y ∈ W) : x + y ∈ W := by
  have e : x + y = shiftT (x 0) (now x + y) := by
    rw [now_shift, shiftT_eq_add_smul, shiftT_eq_add_smul, neg_smul]
    abel
  rw [e]
  exact hb.time _ hy

lemma ray_through (hb : Basin h θ W D) (hi : i ∈ net θ W)
    (hx : x ∈ W) (hx' : ‖coord θ i x‖ ≤ 1) (ht : t ∈ I) (hz : z ∈ box 4) :
    x + (ray h θ W D i).shift t z ∈ W := by
  obtain ⟨-, y, -, hy, ζ, hs, hc⟩ := ray_true hb hi
  have hp := hb.clearance
  apply now_add hb.toRegion
  apply hs.through _ (on_now hb.toRegion hx)
    ((neighbors hp hx' hy).trans (by rlinear [hp])) t ht
  rw [Metric.mem_closedBall, dist_add_left]
  exact (hc t ht z hz).2.trans (mul_le_mul_of_nonneg_left (by rlinear [hp]) ht.1)

lemma ray_finish (hb : Basin h θ W D) (hi : i ∈ net θ W)
    (hx : ‖coord θ i x‖ ≤ 1) (hz : z ∈ box 4) :
    x + (ray h θ W D i).shift 1 z ∈ D := by
  obtain ⟨-, y, -, hy, ζ, hs, hc⟩ := ray_true hb hi
  have hp := hb.clearance
  apply now_add hb.terminal.toRegion
  exact hs.finish ((dist_add_add_le ..).trans
    ((add_le_add (neighbors hp hx hy) (hc 1 unitInterval.one_mem z hz).2).trans
      (by rlinear [hp])))

structure Exposure (h θ : ℝ) (i : Index) (r : Ray 4) : Prop where
  speed : ∀ t ∈ I, ∀ z ∈ box 4, ‖r.vel t z‖ ≤ 2 * |log h| ^ (0.1 : ℝ)
  atPoint : ∀ t ∈ I, ∀ z ∈ box 4, ∀ x, ‖coord θ i x‖ ≤ 1 →
    x + r.shift t z ∈ sourceAnn ∧
      (radius h (x + r.shift t z) < √h / 2 →
        ‖r.vel t z‖ ≤ 2 * h ^ (0.2 : ℝ))

lemma shift_bound {r : Ray 4} (hs : Exposure h θ i r) (ht : t ∈ I) (hz : z ∈ box 4) :
    ‖r.shift t z‖ ≤ 2 * |log h| ^ (0.1 : ℝ) * t := by
  have bd t (ht : t ∈ I) : ‖deriv (r.shift · z) t‖ ≤ 2 * |log h| ^ (0.1 : ℝ) := by
    rw [(r.hasDeriv ..).deriv]
    exact hs.speed t ht z hz
  simpa [Ray.shift, Ray.zero, abs_of_nonneg ht.1] using
    (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (r.hasDeriv s z).differentiableAt) bd unitInterval.zero_mem ht

open Ultra

lemma exposure {h θ : Hy ℝ} {W D : Hy (Set (V 4))} {i : Hy Index} {r : Hy (Ray 4)}
    (hh : Ev (0 < h)) (htiny : h ≺[.base] 1) (hl : Ev (1 ≤ |log h|))
    (hb : Ev (Basin h θ W D)) (hr : Ev (TrueTo h θ W D i r)) :
    Ev (Exposure h θ i r) := by
  have hp : Ev (0 < θ) := hb.mono fun b => b.clearance
  have sm : Ev (θ ≤ h^10) := hb.mono fun b => b.small
  have compare : Ev (θ ≤ h ^ (0.2 : ℝ) ∧ θ ≤ |log h| ^ (0.1 : ℝ)) := by
    rw [ev_and]
    constructor <;> ugrow [hp, sm, hh, htiny, hl]
  unfold TrueTo at hr
  simp only [ev_and, ev_exists] at hr
  obtain ⟨-, y, hy, hy', ζ, hr, hc⟩ := hr
  have speed : Ev (∀ t ∈ I, ∀ z ∈ box 4, ‖r.vel t z‖ ≤ 2 * |log h| ^ (0.1 : ℝ)) := by
    filter_upwards [compare, hp, hr, hc] with i cmp hp hr hc t ht z hz
    refine (norm_sub_norm_le _ (deriv ζ t) |> sub_le_iff_le_add.mp).trans ?_
    rw [← dist_eq_norm]
    refine (add_le_add (hc t ht z hz).1 (hr.speed t ht)).trans ?_
    rlinear [hp, cmp.2]
  suffices atPoint : Ev (∀ t ∈ I, ∀ z ∈ box 4, ∀ x, ‖coord θ i x‖ ≤ 1 →
    x + r.shift t z ∈ sourceAnn ∧
      (radius h (x + r.shift t z) < √h / 2 → ‖r.vel t z‖ ≤ 2 * h ^ (0.2 : ℝ))) from
    (speed.and atPoint).mono fun h => ⟨h.1, h.2⟩
  simp only [ev_forall, ev_imp]
  intro t ht z hz x hx
  let u : Hy (V 4) := now x + r.shift t z
  let v : Hy (V 4) := now y + ζ t
  have gap : Ev (‖u - v‖ ≤ θ) := by
    filter_upwards [hp, hy', hx, ht, hz, hc] with j hp hy hx ht hz hc
    rw [← dist_eq_norm]
    refine (dist_add_add_le ..).trans ((add_le_add (neighbors hp hx hy) (hc t ht z hz).2).trans ?_)
    rlinear [hp, mul_le_of_le_one_left (half_pos hp).le ht.2]
  have ds : Ev (|srad u - srad v| < 0.1) := by
    ugrow [srad_gap u v, gap, hp, hh, sm, htiny]
  have dr : Ev (|radius h u - radius h v| < √h / 2) := by
    ugrow [radius_gap h u v, gap, hp, hh, sm, htiny]
  filter_upwards [hh, hp, compare, hb, hy, ht, hz, hr, hc, ds, dr]
    with j hh hp cmp hb hy ht hz hr hc ds dr
  have sv := hb.radial v (hr.through _ (on_now hb.toRegion hy)
    (by simpa using hp.le) t ht (Metric.mem_closedBall_self (mul_nonneg ht.1 hp.le)))
  have eu : u = shiftT (-x 0) (x + r.shift t z) := by
    unfold u
    rw [now_shift, shiftT_eq_add_smul, shiftT_eq_add_smul]
    abel
  rw [eu, srad_shiftT] at ds
  constructor
  · rlinear (expand := [sourceAnn]) [sv, ds]
  · have eq : radius h u = radius h (x + r.shift t z) := by
      rw [eu]
      simp only [radius, srad_shiftT]
      rfl
    rw [← eq]
    intro hs
    have slow : ‖deriv ζ t‖ ≤ h ^ (0.2 : ℝ) := by
      apply hr.slow t ht
      change |srad v - 3| + |v 3| ≤ _
      rlinear (expand := [radius]) [hs, dr, Real.rpow_pos_of_pos hh (0.9 : ℝ)]
    refine (norm_sub_norm_le _ (deriv ζ t) |> sub_le_iff_le_add.mp).trans ?_
    rw [← dist_eq_norm]
    refine (add_le_add (hc t ht z hz).1 slow).trans ?_
    rlinear [hp, cmp.1]

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
