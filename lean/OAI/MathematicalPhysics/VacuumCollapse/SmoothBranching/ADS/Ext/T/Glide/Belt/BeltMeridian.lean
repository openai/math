module

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorTStdLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd

/-!
# Regular meridian coordinates

Towards `Belt.Geometry`. This file collects estimates for the
meridian modes, including the explicit polar↔meridian change needed
away from the infinitesimal regime (cf. `T.Atlas`).

Throughout we track transfer (both models and tameness) with the given
real formulas. That gives the liftability, which we don't separate
from the other regularity calculations here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart Ultra Stage
open scoped Matrix Matrix.Norms.Elementwise

open scoped KBnd KArith

section
variable [Zoom]

section Estimates
variable {a : K}

lemma lim100 (ha : |a| ≤ 100) : Limited a :=
  Limited.of_bound (r := 100) (by rw [map_ofNat]; exact ha)

lemma tiny20 (h : High 0 a) : |a| ≤ 1e-20 := by
  have hk : |a| < K.real (1 / 10 ^ 20) :=
    h.shadows.abs.lt (.real _) (by norm_num)
  rw [map_div₀, map_one, map_pow, map_ofNat] at hk
  exact hk.le.trans (by kbnd [])

lemma low100 (ha : 0.01 ≤ |a|) : Low 0 a :=
  fun h => (not_le_of_gt (by kbnd [] : (1e-20 : K) < 0.01)) (ha.trans (tiny20 h))

lemma rt3 : K.real (√3) = K.sqrt 3 := by rw [← K.sqrt_real, map_ofNat]

lemma pi_bounds : 2 ≤ K.pi ∧ K.pi ≤ 4 :=
  ⟨by simpa only [map_ofNat] using! K.real_strictMono.monotone Real.two_le_pi,
    by simpa only [map_ofNat] using! K.real_strictMono.monotone Real.pi_le_four⟩

variable [GenericAPI.SizeTheory] {n : ℕ}

lemma entry (z : KV n) (i) : |z i| ≤ size z :=
  by
    let j : Cart.Index (KV n) := ⟨i, ()⟩
    exact abs_coord_le_size z j

lemma atom {z : KV n} (h : size z ≤ a) (i) : |z i| ≤ a := (entry z i).trans h

lemma size2 {z : KV 2} (h : |z 0| ≤ a) (k : |z 1| ≤ a) : size z ≤ a := by
  refine size_le_iff.mpr ⟨(abs_nonneg _).trans h, ?_⟩
  rintro ⟨i, _⟩
  fin_cases i
  · exact h
  · exact k

end Estimates

/-! ### Scalar regularity calculations

Pairing transfer with fair bounds. Hol and bound transfer with no
additional loss at fee 0. -/

structure Smooth {n : ℕ} (x : KV n) (f : KV n → K) (g : Hy (V n → ℝ)) : Prop where
  draw : DrawsAt f g x
  fair : FairZ 0 x f

namespace Smooth

variable {n : ℕ} {x : KV n} {f d : KV n → K} {g e : Hy (V n → ℝ)}

lemma const {a : K} {b : Hy ℝ} (h : Reads a b) (p : Price 0 a) :
    Smooth x (fun _ => a) (fun _ => b) := ⟨.const h, .const₀ p⟩

lemma zero : Smooth x (fun _ => 0) (fun _ => 0) := const .zero .zero
lemma one : Smooth x (fun _ => 1) (fun _ => 1) := const .one .one
lemma two : Smooth x (fun _ => 2) (fun _ => 2) :=
  const (.ofNat 2) (Shadows.ofNat 2).price

lemma proj (i : Fin n) (h : Price 0 (x i)) :
    Smooth x (fun y => y i) (fun y => y i) :=
  ⟨DrawsAt.id.apply i, le_rfl, Hol.id.apply i, fun y hy => by
    have hp : Price 0 (y i - x i) := (High.apply hy i).price
    rw [neg_zero, ← sub_add_cancel (y i) (x i)]
    exact hp.add h⟩

lemma add (a : Smooth x f g) (b : Smooth x d e) :
    Smooth x (fun y => f y + d y) (fun y => g y + e y) :=
  ⟨a.draw.add b.draw, a.fair.add b.fair⟩

lemma sub (a : Smooth x f g) (b : Smooth x d e) :
    Smooth x (fun y => f y - d y) (fun y => g y - e y) :=
  ⟨a.draw.sub b.draw, a.fair.sub b.fair⟩

lemma mul (a : Smooth x f g) (b : Smooth x d e) :
    Smooth x (fun y => f y * d y) (fun y => g y * e y) :=
  ⟨a.draw.mul b.draw, by simpa only [add_zero] using a.fair.mul b.fair⟩

lemma neg (a : Smooth x f g) : Smooth x (fun y => -f y) (fun y => -g y) :=
  ⟨a.draw.neg, a.fair.neg⟩

lemma pow (a : Smooth x f g) (n : ℕ) :
    Smooth x (fun y => f y ^ n) (fun y => g y ^ n) :=
  ⟨a.draw.pow n, by simpa only [mul_zero] using a.fair.pow n⟩

variable [ArcTheory]

lemma div (a : Smooth x f g) (b : Smooth x d e) (k : 0.01 ≤ |d x|) :
    Smooth x (fun y => f y / d y) (fun y => g y / e y) :=
  let h := low100 k
  ⟨a.draw.div b.draw h.ne_zero, by simpa only [mul_zero, add_zero] using a.fair.div b.fair h⟩

lemma sqrt [ElemTheory] (a : Smooth x f g) (k : 0.01 ≤ f x) :
    Smooth x (fun y => (f y).sqrt) (fun y => √(g y)) :=
  let h := low100 (k.trans (le_abs_self _))
  ⟨a.draw.sqrt (lt_of_lt_of_le (by kbnd []) k), by
    simpa only [mul_zero, add_zero] using a.fair.sqrt h⟩

section Post
open scoped ContDiff
variable {d : K → K} {e : ℝ → ℝ} {r : ℝ}

omit [ArcTheory] in
lemma regular_unary [TransferTheory] {a : K} (ha : Shadows a r)
    (he : ContDiffAt ℝ ∞ e r)
    (hm : ModelsOn d e (disc 0 a)) :
    DrawsAt d e a ∧ FairZ 0 a d := by
  have hz := (rateZ_standard (s := {r}) (f := e) (by rintro _ rfl; exact he)).mono
    (show disc 0 a ⊆ _ from fun _ hx => ⟨_, rfl, ha.on_disc hx⟩)
  refine ⟨hm.drawsAt hz.tame (.disc _ _), le_rfl, ?_, ?_⟩
  · exact hm.hol_of_rate hz
  · intro b hb
    rw [neg_zero]
    exact (hm hb (.rep b)).price_norm_iff.mpr (hz.value hb (.rep b))

variable [TransferTheory]

lemma unary (a : Smooth x f g) (ha : Shadows (f x) r)
    (he : ContDiffAt ℝ ∞ e r) (hm : ModelsOn d e (disc 0 (f x))) :
    Smooth x (fun y => d (f y)) (fun y => e (g y)) := by
  obtain ⟨hd,hf⟩ := regular_unary ha he hm
  exact ⟨hd.comp a.draw, by simpa only [mul_zero, add_zero] using hf.comp a.fair⟩

lemma exp (a : Smooth x f g) (ha : |f x| ≤ 100) :
    Smooth x (fun y => (f y).exp) (fun y => Real.exp (g y)) := by
  obtain ⟨r,h⟩ := lim100 ha
  exact a.unary h Real.contDiff_exp.contDiffAt
    (fun _ hb _ hy => hy.exp (h.on_disc hb).limited.expOK)

lemma log (a : Smooth x f g) (ha : |f x| ≤ 100) (hl : 0.01 ≤ f x) :
    Smooth x (fun y => (f y).log) (fun y => Real.log (g y)) := by
  obtain ⟨r,h⟩ := lim100 ha
  have hr : 0 < r := by
    have hu : K.real (1 / 100) ≤ f x := by
      rw [map_div₀, map_one, map_ofNat]
      exact le_trans (by kbnd []) hl
    exact lt_of_lt_of_le (by norm_num) ((Shadows.real _).le h hu)
  exact a.unary h (Real.contDiffAt_log.mpr hr.ne')
    (fun _ hb _ hy => hy.log ((h.on_disc hb).pos hr).ne')

end Post
end Smooth

end

variable [Request] [Design] [Block] [Ridge] [Loop]

/-! ### Working scale bounds -/

def margin [Zoom] (b : Belt) := |b.origin 0| + 20 * b.len

structure Small [Zoom] (b : Belt) (w : ℝ) : Prop where
  w_nonneg : 0 ≤ w
  len_price : ExactPrice w b.len
  len_pos : 0 < b.len
  s_pos : 0 < b.mag.s
  s_le : b.mag.s ≤ 1e-20
  margin_eq : b.margin = b.mag.D * K.real (|Loop.r b.lane| + 20 * Loop.L b.lane)
  margin_s : b.margin ≤ b.mag.s * 1e-20

-- D = s * ε * ε, so the margin actually has an additional factor ε.

lemma threshold [Loop.Layout] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ [Zoom] (b : Belt) (v : ℝ),
      b.mag.Valid v → b.mag.ε ≤ K.real δ → b.Small (v * DVal) := by
  let pad l := |Loop.r l| + 20 * Loop.L l
  obtain ⟨M, mp, cov⟩ : ∃ M, 0 < M ∧ ∀ l, pad l ≤ M := by
    obtain ⟨m,hm⟩ := Finite.exists_le fun i => pad (.disk i)
    refine ⟨max 1 (max (pad .main) m), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
    rintro (_|i)
    · exact le_max_of_le_right (le_max_left ..)
    · exact le_max_of_le_right ((hm i).trans (le_max_right ..))
  refine ⟨min (1/10^20) (1/M), lt_min (by norm_num) (one_div_pos.mpr mp), ?_⟩
  intro _ b v h εd
  have εs : b.mag.ε ≤ 1e-20 := by
    apply (εd.trans (K.real_strictMono.monotone (min_le_left ..))).trans
    rw [map_div₀, map_one, map_pow, map_ofNat]; kbnd []
  have εm : b.mag.ε * K.real (pad b.lane) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (K.real_strictMono.monotone (cov _)) (h.pos _).le).trans
    have mK := (Shadows.real M).pos mp
    apply (le_div_iff₀ mK).mp
    simpa only [map_div₀, map_one] using
      εd.trans (K.real_strictMono.monotone (min_le_right ..))
  have id : DVal = sVal + εVal + εVal := by unfold DVal sVal; karith
  have lp := Loop.Layout.L_pos b.lane
  have sl : b.mag.s ≤ b.mag.ε := (h.anti εVal_lt_sVal).le
  have Dp : 0 < b.mag.D := h.pos _
  have ab (r : ℝ) : K.real |r| = |K.real r| := by
    rw [abs_eq_max_neg, K.real_strictMono.monotone.map_max, map_neg]; rfl
  have me : b.margin = b.mag.D * K.real (pad b.lane) := by
    unfold margin origin len pad
    rw [vec2_zero, abs_mul, abs_of_pos Dp, map_add, ab, map_mul, map_ofNat]
    karith
  refine ⟨mul_nonneg h.weight ?_, ?_, mul_pos Dp ((Shadows.real _).pos lp), h.pos _,
    sl.trans εs, me, ?_⟩
  · rw [id]; exact (add_pos (add_pos sVal_pos εVal_pos) εVal_pos).le
  · simpa only [add_zero] using!
      (h.exactPrice DVal).mul ((Shadows.real _).exactPrice lp.ne')
  · rw [me, Magnitude.D, id, h.add, h.add, mul_assoc]
    have sp := h.pos sVal
    exact (mul_le_of_le_one_right (mul_nonneg sp.le (h.pos _).le) εm).trans
      (mul_le_mul_of_nonneg_left εs sp.le)

lemma small_base [Loop.Layout] [Zoom] (l : Lane) : (base l).Small DVal := by
  obtain ⟨δ,dp,h⟩ := threshold
  rw [← one_mul DVal]
  apply h
  · exact ⟨zero_le_one, fun t => by rw [one_mul]; exact ExactPrice.mon t,
      mon_pos, mon_zero, mon_add, mon_strictAnti⟩
  · have ht : High 0 (base l).mag.ε := ⟨_, εVal_pos, Price.mon _⟩
    exact (ht.shadows.lt (.real δ) dp).le

section

variable [Zoom] {b : Belt} {w : ℝ}

namespace Small

variable (s : b.Small w)
include s

lemma rad : |b.mag.rad - 3| ≤ 1e-20 := by
  rw [Magnitude.rad, ridgeR, map_div₀, map_one, map_ofNat]
  kbnd [s.s_pos, s.s_le]

lemma spin : |b.mag.spin| ≤ 1e-20 := by
  rw [Magnitude.spin, rt3]
  kbnd [s.s_pos, s.s_le]

lemma margin : b.margin ≤ 1e-20 :=
  s.margin_s.trans (by kbnd [s.s_pos, s.s_le])

lemma len_tiny : b.len ≤ 1e-20 := by
  apply le_trans _ s.margin
  unfold Belt.margin
  karith [abs_nonneg (b.origin 0), s.len_pos]

lemma tiny_origin : |b.origin 0| ≤ 1e-20 :=
  (le_add_of_nonneg_right (mul_nonneg (by kbnd []) s.len_pos.le)).trans s.margin

lemma rad_pos : 0 < b.mag.rad := by kbnd [s.rad]

/-! ### Meridian inversion

Here we parallel `Atlas`, with absolute numerical tolerances
instead of assuming shadows at 0 or 3.
-/

variable {r t : K}

lemma deltaBounds (h : |r - 3| ≤ 0.5) : b.mag.delta r ∈ Set.Icc 1 6 := by
  have e : b.mag.delta r = (r-1)^2 - 1 + b.mag.spin^2 := by
    unfold Magnitude.delta KerrK.delta; karith
  rw [e]
  kbnd [h, s.spin]

lemma iso (h : |r - 3| ≤ 0.5) : b.mag.iso r ∈ Set.Icc 2 6 := by
  unfold Magnitude.iso; kbnd [h, s.deltaBounds h]

lemma isoCenter :
    b.mag.iso b.mag.rad ∈ Set.Icc 3.732050807568877 3.732050807568878 := by
  unfold Magnitude.iso Magnitude.delta KerrK.delta
  kbnd [s.rad, s.spin]

lemma iso_ne : b.mag.iso b.mag.rad ≠ 0 := by kbnd [s.isoCenter]

lemma arg (h : |t| ≤ 1e-20) : |t / b.mag.rad| ≤ 100 := by kbnd [h, s.rad]

lemma ok (h : |t| ≤ 1e-20) : ExpOK (t / b.mag.rad) :=
  (lim100 (s.arg h)).expOK

lemma amp (h : |t| ≤ 1e-20) :
    b.mag.amp t ∈ Set.Icc 3.73205080756887 3.73205080756888 := by
  let u := t / b.mag.rad
  have hu : |u| ≤ 1e-20 := by unfold u; kbnd [h, s.rad]
  have g : ExpOK u := s.ok h
  have gn : ExpOK (-u) := (lim100 (by kbnd [hu])).expOK
  have lo := K.add_one_le_exp g
  have up : u.exp ≤ 1 / (-u + 1) :=
    (le_div_iff₀ (by kbnd [hu])).mpr (calc
      _ ≤ u.exp * (-u).exp :=
        mul_le_mul_of_nonneg_left (K.add_one_le_exp gn) (K.exp_nonneg g)
      _ = 1 := by rw [← K.exp_add g gn, add_neg_cancel, K.exp_zero])
  change b.mag.iso b.mag.rad * u.exp ∈ _
  kbnd [s.isoCenter, hu, lo, up]

lemma amp_ne (h : |t| ≤ 1e-20) : b.mag.amp t ≠ 0 := by kbnd [s.amp h]

lemma radius (h : |t| ≤ 1e-20) : |b.mag.radius t - 3| ≤ 1e-14 := by
  rw [Magnitude.radius]; kbnd [s.amp h, s.spin]

lemma sqrt_radius (h : |t| ≤ 1e-20) :
    (b.mag.delta (b.mag.radius t)).sqrt = b.mag.amp t - (b.mag.radius t - 1) := by
  apply K.sqrt_eq (by kbnd [s.amp h, s.radius h])
  unfold Magnitude.delta KerrK.delta Magnitude.radius
  karith [div_mul_cancel₀ (1 - b.mag.spin ^ 2) (s.amp_ne h)]

lemma scale (h : |t| ≤ 1e-20) : b.mag.scaleR t ∈ Set.Icc 0.574 0.581 := by
  rw [Magnitude.scaleR, s.sqrt_radius h]; kbnd [s.amp h, s.radius h, s.rad]

lemma distance_radius (h : |t| ≤ 1e-20) :
    b.mag.distance (b.mag.radius t) = t := by
  have e : b.mag.iso (b.mag.radius t) = b.mag.amp t := by
    rw [Magnitude.iso, s.sqrt_radius h]; karith
  have hp : 0 < (t / b.mag.rad).exp :=
    lt_of_lt_of_le (by kbnd [h, s.rad]) (K.add_one_le_exp (s.ok h))
  rw [Magnitude.distance, e, Magnitude.amp, mul_div_cancel_left₀ _ s.iso_ne,
    K.log_exp (s.ok h) hp, mul_div_cancel₀ _ s.rad_pos.ne']

lemma radius_distance (h : |r - 3| ≤ 0.5) : b.mag.radius (b.mag.distance r) = r := by
  have p : 0 < b.mag.iso r / b.mag.iso b.mag.rad := by kbnd [s.iso h, s.isoCenter]
  have e : b.mag.amp (b.mag.distance r) = b.mag.iso r := by
    rw [Magnitude.amp, Magnitude.distance, mul_div_cancel_left₀ _ s.rad_pos.ne',
      K.exp_log p, mul_div_cancel₀ _ s.iso_ne]
  have sq := K.sq_sqrt (by kbnd [s.deltaBounds h] : 0 ≤ b.mag.delta r)
  have he : (1 - b.mag.spin ^ 2) / b.mag.iso r = r - 1 - (b.mag.delta r).sqrt := by
    apply (div_eq_iff (by kbnd [s.iso h])).mpr
    unfold Magnitude.iso Magnitude.delta KerrK.delta
    unfold Magnitude.delta KerrK.delta at sq
    karith [sq]
  rw [Magnitude.radius, e, he, Magnitude.iso]; karith

lemma radius_zero : b.mag.radius 0 = b.mag.rad := by
  have hr : |b.mag.rad - 3| ≤ 0.5 := by kbnd [s.rad]
  have hz : b.mag.distance b.mag.rad = 0 := by
    rw [Magnitude.distance, div_self s.iso_ne, K.log_one, mul_zero]
  rw [← hz, s.radius_distance hr]

section

variable {A : Type} [Add A] [SMul K A] {f : A → K} {p v : A} {d : K}

omit [Request] [Design] [Block] [Ridge] [Loop] s in
lemma divChain (hd : HasDifZ f p v d) (a : K) :
    HasDifZ (fun y => f y / a) p v (d / a) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using hd.mul (.const a⁻¹)

variable [ElemTheory]

lemma radiusChain (hd : HasDifZ f p v d) (h : |f p| ≤ 1e-20) :
    HasDifZ (fun y => b.mag.radius (f y)) p v (b.mag.scaleR (f p) * d) := by
  have da : HasDifZ (fun y => b.mag.amp (f y)) p v (b.mag.amp (f p) * (d / b.mag.rad)) :=
    ((HasDifZ.const _).mul ((divChain hd _).exp (s.ok h))).congr_value
      (by unfold Magnitude.amp; karith)
  have de (k : K) : HasDifZ (fun y => k / b.mag.amp (f y)) p v
      (-(k / b.mag.amp (f p)) * (d / b.mag.rad)) := by
    refine ((HasDifZ.const _).div da (s.amp_ne h)).congr_value ?_
    apply (div_eq_iff (pow_ne_zero _ (s.amp_ne h))).mpr
    karith [div_mul_cancel₀ k (s.amp_ne h) * (b.mag.amp (f p) * (d / b.mag.rad))]
  refine ((HasDifZ.const _).add (divChain (da.add (de _)) _)).congr_value ?_
  rw [Magnitude.scaleR, s.sqrt_radius h]; unfold Magnitude.radius; karith

lemma distanceChain (hd : HasDifZ f p v d) (h : |f p - 3| ≤ 0.5) :
    HasDifZ (fun y => b.mag.distance (f y)) p v
      (b.mag.rad / (b.mag.delta (f p)).sqrt * d) := by
  have pD : 0 < b.mag.delta (f p) := by kbnd [s.deltaBounds h]
  let root := (b.mag.delta (f p)).sqrt
  have rn : root ≠ 0 := (K.sqrt_pos.mpr pD).ne'
  have da : HasDifZ (fun y => b.mag.delta (f y)) p v (2 * (f p - 1) * d) :=
    (((hd.pow 2).sub ((HasDifZ.const _).mul hd)).add (.const _)).congr_value
      (by rw [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl]; karith)
  have di : HasDifZ (fun y => b.mag.iso (f y)) p v (b.mag.iso (f p) * (d / root)) := by
    refine ((hd.sub (.const _)).add (da.sqrt pD)).congr_value ?_
    rw [Magnitude.iso, div_mul_eq_div_div]
    change _ + _ / root = (_ + root) * _
    karith [mul_div_cancel₀ d rn]
  have ne : b.mag.iso (f p) / b.mag.iso b.mag.rad ≠ 0 :=
    div_ne_zero (by kbnd [s.iso h]) s.iso_ne
  have dl : HasDifZ (fun y => (b.mag.iso (f y) / b.mag.iso b.mag.rad).log) p v (d / root) :=
    ((divChain di _).log ne).congr_value ((div_eq_iff ne).mpr (by karith))
  exact ((HasDifZ.const _).mul dl).congr_value (by unfold root; karith)

end

lemma radius_bound [ElemTheory] [IntegrationTheory] (h : |t| ≤ 1e-20) :
    |b.mag.radius t - b.mag.rad| ≤ |t| := by
  have bd : ∀ x ∈ Set.Icc (0:K) 1, |x*t| ≤ 1e-20 := fun x hx => by kbnd [h,hx]
  have lift : LiftsOn (fun x => b.mag.radius (x*t)) (Set.Icc (0:K) 1) :=
    let la : LiftsOn (fun x => b.mag.amp (x*t)) (Set.Icc (0:K) 1) :=
      (LiftsOn.const _).mul (((LiftsOn.id.mul (.const _)).div (.const _) (fun _ _ =>
        s.rad_pos.ne')).exp (fun x hx => s.ok (bd x hx)))
    (LiftsOn.const _).add ((la.add
      ((LiftsOn.const _).div la (fun x hx => s.amp_ne (bd x hx)))).div (.const _)
      (fun _ _ => by kbnd []))
  have der : ∀ x ∈ Set.Ioo (0:K) 1,
      HasDifZ (fun z => b.mag.radius (z*t)) x 1 (b.mag.scaleR (x*t) * t) := fun x hx =>
    s.radiusChain ((HasDifZ.id.mul (.const _)).congr_value (by karith))
      (bd x (Set.Ioo_subset_Icc_self hx))
  obtain ⟨x,hx,e⟩ := mean_valueZ zero_lt_one lift der
  rw [one_mul, zero_mul, s.radius_zero, sub_zero, mul_one] at e
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by
    kbnd [s.scale (bd x (Set.Ioo_subset_Icc_self hx))])

/-! ### Lane coordinates -/

lemma z_x (u : KV 2) : b.z (b.x u) = u := by
  rw [x, z, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s.len_pos.ne', one_smul]

lemma x_z (u : KV 2) : b.x (b.z u) = u := by
  rw [x, z, smul_smul, mul_inv_cancel₀ s.len_pos.ne', one_smul, add_sub_cancel]

lemma toPolar_ofPolar {p : KV 2} (hp : |p 0 - 3| ≤ 0.5) :
    b.toPolar (b.ofPolar p) = p := by
  rw [ofPolar, toPolar, s.x_z]
  exact ext2 (s.radius_distance hp) (mul_div_cancel_left₀ (p 1) s.rad_pos.ne')

section

variable [GenericAPI.SizeTheory] {z : KV 2}

lemma x_margin (h : size z ≤ 20) (i) : |b.x z i| ≤ b.margin := by
  have ho : |b.origin i| ≤ |b.origin 0| := by
    fin_cases i
    · exact le_rfl
    · change |(0:K)| ≤ _
      rw [abs_zero]
      exact abs_nonneg _
  refine (abs_add_le (b.origin i) (b.len * z i)).trans (add_le_add ho ?_)
  rw [abs_mul, abs_of_pos s.len_pos, mul_comm 20]
  exact mul_le_mul_of_nonneg_left (atom h _) s.len_pos.le

lemma x_small (h : size z ≤ 20) (i) : |b.x z i| ≤ 1e-20 :=
  (s.x_margin h i).trans s.margin

lemma ofPolar_toPolar (h : size z ≤ 20) : b.ofPolar (b.toPolar z) = z := by
  have he : b.mag.unmer (b.toPolar z) = b.x z :=
    ext2 (s.distance_radius (s.x_small h _))
      (mul_div_cancel₀ (b.x z 1) s.rad_pos.ne')
  rw [ofPolar, he, s.z_x]

lemma toPolarLoc (h : size z ≤ 20) :
    |b.toPolar z 0 - 3| ≤ 1e-14 ∧ |b.toPolar z 1| ≤ 1e-20 := by
  refine ⟨s.radius (s.x_small h _), ?_⟩
  change |b.x z 1 / _| ≤ _
  kbnd [s.x_small h 1, s.rad]

lemma toPolar_mem (h : size z ≤ 20) : b.toPolar z ∈ target := by
  change |_ - _| ≤ _ ∧ |_| ≤ _; kbnd [s.toPolarLoc h]

lemma toPolar_near (h : size z ≤ 20) : size (b.toPolar z - vec2 3 0) ≤ 0.000001 :=
  size2 (by
    change |b.toPolar z 0 - 3| ≤ _; kbnd [s.toPolarLoc h]) (by
    change |b.toPolar z 1 - 0| ≤ _; kbnd [s.toPolarLoc h])

lemma toPolar_bound [IntegrationTheory] [ElemTheory] (h : size z ≤ 20) :
    size (b.toPolar z - vec2 b.mag.rad 0) ≤ b.mag.D *
      K.real (|Loop.r b.lane| + 20 * Loop.L b.lane) := by
  rw [← s.margin_eq]
  refine size2 ((s.radius_bound (s.x_small h 0)).trans (s.x_margin h _)) ?_
  change |b.x z 1 / b.mag.rad - 0| ≤ _
  rw [sub_zero, abs_div]
  exact (div_le_self (abs_nonneg _) (by kbnd [s.rad])).trans (s.x_margin h 1)

lemma scaleR_bounds (h : size z ≤ 20) :
    b.mag.scaleR (b.x z 0) ∈ Set.Icc 0.574 0.581 := s.scale (s.x_small h 0)

lemma toPolarChain [ElemTheory] {A : Type} [Add A] [SMul K A] {p u : A} {v : KV 2}
    {f : A → KV 2} (hf : HasDifZ f p u v) (h : size (f p) ≤ 20) :
    HasDifZ (fun q => b.toPolar (f q)) p u
      (b.len • (b.mag.merJac (b.x (f p)) *ᵥ v)) := by
  have hx : HasDifZ (fun q => b.x (f q)) p u (b.len • v) :=
    ((HasDifZ.const _).add (hf.const_smul _)).congr_value (zero_add _)
  have hx' (i) : HasDifZ (fun q => b.x (f q) i) p u (b.len * v i) := hx.apply i
  apply hasDifZ_pi_iff.mpr
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Magnitude.merJac, Matrix.mulVec_diagonal]
  fin_cases i
  · exact (s.radiusChain (hx' 0) (s.x_small h _)).congr_value (mul_left_comm _ _ _)
  · exact (divChain (hx' 1) _).congr_value (by change _ = b.len * (b.mag.rad⁻¹ * v 1); karith)

end

end Small

/-! ### Regularity with a real counterpart

For pure regularity, use the canonical link to get liftability.
We combine with fair bounds through the portion at price zero;
rotation in an arbitrary (not necessarily limited) angle,
time, and the inverse-length cost are handled separately. -/

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma exists_link (b : Belt) : ∃ r, b.Link r :=
  ⟨⟨fun t => rep (b.mag.pow t), b.lane⟩, (fun _ => .rep _), .of_forall rfl⟩

variable {r : Hy BeltR}

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma Link.laneFn (l : b.Link r) (g : Lane → ℝ) :
    Reads (K.real (g b.lane)) (g r.lane) :=
  (Reads.real _).congr (l.lane.mono (fun e => (congrArg g e).symm))

omit [Ridge] in
lemma Link.len (l : b.Link r) : Reads b.len r.len :=
  (l.pow DVal).mul (l.laneFn Loop.L)

namespace Small

variable (s : b.Small w) (l : b.Link r)
include s l

section

variable {n : ℕ} {p : KV n} {f : KV n → K} {g : Hy (V n → ℝ)}

lemma sLength : Smooth p (fun _ => b.len) (fun _ => r.len) :=
  .const l.len ((lim100 (by kbnd [s.len_pos, s.len_tiny])).price)

lemma sOrigin (i) : Smooth p (fun _ => b.origin i) (fun _ => r.origin i) := by
  fin_cases i
  · exact Smooth.const ((l.pow DVal).mul (l.laneFn Loop.r))
      (show Price 0 (b.origin 0) from (lim100 (by kbnd [s.tiny_origin])).price)
  · exact Smooth.zero

lemma sRad : Smooth p (fun _ => b.mag.rad) (fun _ => r.rad) := by
  apply Smooth.const
  · exact (Reads.ofNat 3).add ((l.pow sVal).mul (.real ridgeR))
  · exact (lim100 (by kbnd [s.rad])).price

lemma sSpin : Smooth p (fun _ => b.mag.spin) (fun _ => r.spin) := by
  apply Smooth.const
  · exact ((Reads.real (√3)).mul (l.pow sVal)).div (.ofNat 2) (by kbnd [])
  · exact (lim100 (by kbnd [s.spin])).price

lemma sDelta (hf : Smooth p f g) : Smooth p
    (fun q => b.mag.delta (f q)) (fun q => Kerr.delta r.spin (g q)) :=
  ((hf.pow 2).sub (.mul .two hf)).add ((s.sSpin l).pow 2)

omit l in
lemma rFloor : 0.01 ≤ |b.mag.rad| := by kbnd [s.rad]

variable [ArcTheory] [ElemTheory]

lemma sRoot (hf : Smooth p f g) (h : |f p - 3| ≤ 0.5) : Smooth p
    (fun q => (b.mag.delta (f q)).sqrt) (fun q => √(Kerr.delta r.spin (g q))) :=
  (s.sDelta l hf).sqrt (by kbnd [s.deltaBounds h])

lemma sIso (hf : Smooth p f g) (h : |f p - 3| ≤ 0.5) : Smooth p
    (fun q => b.mag.iso (f q)) (fun q => Atlas.Raw.iso r.spin (g q)) :=
  (hf.sub .one).add (s.sRoot l hf h)

lemma sCenter : Smooth p
    (fun _ => b.mag.iso b.mag.rad) (fun _ => Atlas.Raw.iso r.spin r.rad) :=
  s.sIso l (s.sRad l) (by kbnd [s.rad])

variable [TransferTheory]

lemma sRadius (hf : Smooth p f g) (h : |f p| ≤ 1e-20) : Smooth p
    (fun q => b.mag.radius (f q)) (fun q => Atlas.Raw.radius r.spin r.rad (g q)) :=
  let ha : Smooth p (fun q => b.mag.amp (f q))
      (fun q => Atlas.Raw.amp r.spin r.rad (g q)) :=
    (s.sCenter l).mul ((hf.div (s.sRad l) s.rFloor).exp (s.arg h))
  Smooth.one.add ((ha.add ((Smooth.one.sub ((s.sSpin l).pow 2)).div ha
    (by kbnd [s.amp h]))).div .two (by kbnd []))

lemma sScale (hf : Smooth p f g) (h : |f p| ≤ 1e-20) : Smooth p
    (fun q => b.mag.scaleR (f q)) (fun q => r.scaleR (g q)) :=
  (s.sRoot l (s.sRadius l hf h) (by kbnd [s.radius h])).div (s.sRad l) s.rFloor

lemma sDistance (hf : Smooth p f g) (h : |f p - 3| ≤ 0.5) : Smooth p
    (fun q => b.mag.distance (f q)) (fun q => Atlas.Raw.distance r.spin r.rad (g q)) :=
  (s.sRad l).mul (((s.sIso l hf h).div (s.sCenter l) (by kbnd [s.isoCenter])).log
    (by kbnd [s.iso h, s.isoCenter]) (by kbnd [s.iso h, s.isoCenter]))

end

end Small

/-- Calculation output at a point, both kinds of regularity. -/
structure Local {n : ℕ} (w : ℝ) (p : KV n) (f : KV n → KV 2)
    (g : Hy (V n → V 2)) : Prop where
  draw : DrawsAt f g p
  hol : Hol f (disc 0 p)
  price : ∀ y ∈ disc 0 p, Price (-w) (f y)

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma adapted {n : ℕ} {U : Set (KV n)} {f : KV n → KV 2} {g : Hy (V n → V 2)}
    (h : ∀ p ∈ U, Local w p f g) : Adapted 0 U f :=
  ⟨⟨g, modelsOn_of_drawsAt fun p hp => (h p hp).draw⟩, fun p hp => (h p hp).hol⟩

namespace Small

variable (s : b.Small w) (l : b.Link r)
include s l

section

variable {n : ℕ} {p : KV n} {f : KV n → KV 2} {g : Hy (V n → V 2)}

lemma sX (hf : ∀ i, Smooth p (fun q => f q i) (fun q => g q i)) (i) :
    Smooth p (fun q => b.x (f q) i) (fun q => r.x (g q) i) :=
  (s.sOrigin l i).add ((s.sLength l).mul (hf i))

lemma sZ (hf : ∀ i, Smooth p (fun q => f q i) (fun q => g q i)) :
    Local w p (fun q => b.z (f q)) (fun q => r.z (g q)) := by
  have dr : DrawsAt (fun q => f q - b.origin) (fun q => g q - r.origin) p :=
    .pi (fun i => ((hf i).sub (s.sOrigin l i)).draw)
  have fr : FairZ 0 p (fun q => f q - b.origin) :=
    .pi le_rfl (fun i => ((hf i).sub (s.sOrigin l i)).fair)
  refine ⟨(DrawsAt.const (l.len.inv s.len_pos.ne')).smul dr,
    (Hol.const _).smul fr.hol, fun q hq => ?_⟩
  simpa only [neg_zero, add_zero] using! s.len_price.inv.price.smul (fr.bound q hq)

variable [ArcTheory] [ElemTheory] [TransferTheory]

lemma sTo [GenericAPI.SizeTheory]
    (hf : ∀ i, Smooth p (fun q => f q i) (fun q => g q i))
    (h : size (f p) ≤ 20) (i) :
    Smooth p (fun q => b.toPolar (f q) i) (fun q => r.toPolar (g q) i) := by
  fin_cases i
  · exact s.sRadius l (s.sX l hf 0) (s.x_small h _)
  · exact (s.sX l hf 1).div (s.sRad l) s.rFloor

lemma sOf (hf : ∀ i, Smooth p (fun q => f q i) (fun q => g q i))
    (h : |f p 0 - 3| ≤ 0.5) :
    Local w p (fun q => b.ofPolar (f q)) (fun q => r.ofPolar (g q)) := by
  have hu (i) : Smooth p (fun q => b.mag.unmer (f q) i) (fun q => r.unmer (g q) i) := by
    fin_cases i
    · exact s.sDistance l (hf 0) h
    · exact (s.sRad l).mul (hf 1)
  exact s.sZ l (f := fun q => b.mag.unmer (f q)) (g := fun q => r.unmer (g q)) hu

end

variable [ArcTheory] [ElemTheory] [TransferTheory]

lemma toLocal [GenericAPI.SizeTheory] {z : KV 2} (h : size z ≤ 20) :
    Local 0 z b.toPolar r.toPolar :=
  let sm i := s.sTo l (f := fun q => q) (g := fun q => q) (fun j =>
    Smooth.proj j ((lim100 (by kbnd [atom h j])).price)) h i
  let fair : FairZ 0 z b.toPolar := .pi le_rfl (fun i => (sm i).fair)
  ⟨.pi (fun i => (sm i).draw), fair.hol, fair.bound⟩

lemma ofLocal {p} (h : p ∈ target) :
    Local w p b.ofPolar r.ofPolar := by
  have hp (i) : Price 0 (p i) := by
    refine (lim100 ?_).price
    fin_cases i
    · change |p 0| ≤ _; kbnd [h.1]
    · change |p 1| ≤ _; kbnd [h.2]
  exact s.sOf l (f := fun q => q) (g := fun q => q)
    (fun i => .proj i (hp i)) h.1

end Small

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt
