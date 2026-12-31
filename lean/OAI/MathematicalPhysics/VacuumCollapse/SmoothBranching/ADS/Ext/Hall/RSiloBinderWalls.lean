module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Erosion of the compact arena tests

We work in zoomed fields. The margins are very different on different
parts of the test: e.g., the angular erosion budget is on scale
`1 / X`; motion of the inner front is on a much smaller scale.
We need *inclusions*, not a fine analysis of level sets (e.g.,
the split of a cone into subcones). The possibly nonsmooth scores
suffice and we just use Lipschitz estimates, including angular
estimates at the scale of a unit covector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall

set_option autoImplicit false

public section

open Ultra ZoomCalc

variable [Zoom]

local notation "V" => Fin 4 → K
local notation "W" => Fin 3 → K

variable {w p : ℝ} {a : Hall K} {z z' : V} {ξ ξ' : W}

/-! ## Some valuation manipulations -/

section
variable {x y x' y' : K}

omit [Zoom] in
private theorem stable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {x y : A} (h : ExactPrice 0 x) (e : High 0 (y - x)) : ExactPrice 0 y := by
  simpa only [add_sub_cancel] using h.add e

private theorem dsub (h : Price p (x' - x)) (g : Price p (y' - y)) :
    Price p ((x' - y') - (x - y)) := by
  rw [sub_sub_sub_comm]
  exact h.sub g

private theorem dabs (h : Price p (x' - x)) : Price p (|x'| - |x|) :=
  h.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)

private theorem dconst (c : K) : Price p (c - c) := by rw [sub_self]; exact Price.zero

private theorem dneg (h : Price p (x' - x)) : Price p (-x' - (-x)) := by
  rw [neg_sub_neg]
  exact h.sub_symm

private theorem dmax (h : Price p (x' - x)) (g : Price p (y' - y)) :
    Price p (max x' y' - max x y) := by
  have lip := abs_max_sub_max_le_max x' y' x y
  rcases le_max_iff.mp lip with h'|g'
  · exact h.of_abs_le h'
  · exact g.of_abs_le g'

private theorem dmin (h : Price p (x' - x)) (g : Price p (y' - y)) :
    Price p (min x' y' - min x y) := by
  rcases le_max_iff.mp (abs_min_sub_min_le_max x' y' x y) with h' | g'
  · exact h.of_abs_le h'
  · exact g.of_abs_le g'

private theorem dmul (h : Price p (x' - x)) (g : Price p (y' - y))
    (hx : Price 0 x) (hy : Price 0 y') :
    Price p (x' * y' - x * y) := by
  apply Price.sub_trans (b := x * y')
  · simpa only [add_zero, sub_mul] using h.mul hy
  · simpa only [zero_add, mul_sub] using hx.mul g

private theorem ddiv (hp : 0 < p)
    (h : Price p (x' - x)) (g : Price p (y' - y))
    (hx : Price 0 x) (hy : ExactPrice 0 y) :
    Price p (x' / y' - x / y) := by
  have hy' := stable hy (g.high hp)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply dmul h _ hx (by simpa only [neg_zero] using hy'.low.inv)
  rw [inv_sub_inv' hy'.ne_zero hy.ne_zero]
  simpa only [neg_zero, zero_add, add_zero] using (hy'.low.inv.mul g.sub_symm).mul hy.low.inv

end

/-! ## Cost of the scores -/

private theorem len (ξ : W) : length ξ = krad ξ := (krad_def _).symm

theorem length_exact (he : ExactPrice p ξ) : ExactPrice p (length ξ) :=
  len ξ ▸ he.krad

theorem length_lip (h : Price p (ξ' - ξ)) : Price p (length ξ' - length ξ) := by
  rw [len, len]
  exact h.krad_sub

private theorem spatial (hz : Price p (radius z)) : Price p (spatialPart z) := by
  rw [radius, len] at hz
  exact price_krad_iff.mp hz

theorem radius_lip (h : Price p (z' - z)) : Price p (radius z' - radius z) :=
  length_lip (ξ' := spatialPart z') (ξ := spatialPart z) (fun i => h i.succ)

theorem Sound.floor_lip (a' : a.Sound w) (hp : w < p) (h : Price p (z' - z)) :
    Price (p - w) (a.floor z' - a.floor z) := by
  unfold floor
  apply dmax _ (a'.off_lip hp h)
  apply dsub _ (dconst _)
  rw [← sub_mul]
  apply Price.mono _ (sub_le_self p a'.nonneg)
  simpa only [add_zero] using (dabs (dsub (radius_lip h) (dconst 3))).mul (.ofNat 4)

section Angle
variable (hp : 0 < p) (hz : ExactPrice 0 (radius z)) (he : ExactPrice 0 ξ)
  (h : Price p (z' - z)) (g : Price p (ξ' - ξ))
include hp hz he h g

private theorem angleFrac {u u' : K} (hu : Price p (u' - u)) (pu : Price 0 u) :
    Price p (u' / (radius z' * length ξ') - u / (radius z * length ξ)) :=
  ddiv hp hu
    (dmul (radius_lip h) (length_lip g) hz.price
      (length_exact (stable he (g.high hp))).price)
    pu (by simpa only [add_zero] using hz.mul (length_exact he))

theorem radial_lip : Price p (radial z' ξ' - radial z ξ) := by
  apply angleFrac hp hz he h g
  · rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    exact Price.sum (fun i _ =>
      dmul (h i.succ) (g i) (spatial hz.price i) ((stable he (g.high hp)).price i))
  · simpa only [add_zero] using (spatial hz.price).kdot he.price

theorem inclination_lip : Price p (inclination z' ξ' - inclination z ξ) := by
  have zx : Price 0 (z 1) := spatial hz.price 0
  have zy : Price 0 (z 2) := spatial hz.price 1
  have e := (stable he (g.high hp)).price
  apply angleFrac hp hz he h g
  · exact dneg (dsub (dmul (h 1) (g 1) zx (e 1)) (dmul (h 2) (g 0) zy (e 0)))
  · exact (((zx.mul (he.price 1)).sub (zy.mul (he.price 0))).mono (zero_add _).ge).neg

end Angle

theorem Sound.R_lip (a' : a.Sound w) (h : Price p (z' - z)) :
    Price (p - w) (a.R z' - a.R z) := by
  rw [R, R, ← sub_div]
  exact (dsub (radius_lip h) (dconst 3)).div a'.s_low

theorem Sound.signal_lip (a' : a.Sound w)
    (hp : 0 < p) (hz : ExactPrice 0 (radius z)) (he : ExactPrice 0 ξ)
    (h : Price p (z' - z)) (g : Price p (ξ' - ξ)) :
    Price (p - w) (a.signal z' ξ' - a.signal z ξ) := by
  have c := (inclination_lip hp hz he h g).mono (sub_le_self p a'.nonneg)
  have r := a'.R_lip h
  unfold signal
  apply dmax
  · rw [← sub_div]
    exact (dabs (radial_lip hp hz he h g)).div a'.s_low
  · exact dmin (dabs (dsub r c)) (dmax
      (dabs (dsub r (dconst _)))
      (dsub (dconst 1) (dabs c)))

/-! ## Time independence -/

theorem spatialPart_time (t : K) (z : V) :
    spatialPart (AxK.shiftT t z) = spatialPart z := by
  ext i
  fin_cases i <;> rfl

theorem radius_time (t : K) (z : V) : radius (AxK.shiftT t z) = radius z :=
  congrArg length (spatialPart_time t z)

theorem signal_time (a : Hall K) (t : K) (z : V) (ξ : W) :
    a.signal (AxK.shiftT t z) ξ = a.signal z ξ := by
  unfold signal inclination radial R
  rw [radius_time, spatialPart_time]
  rfl

theorem cone_time (a : Hall K) (t : K) (μ : K) (z : V) (ξ : W) :
    a.Cone μ (AxK.shiftT t z) ξ ↔ a.Cone μ z ξ := by
  unfold Cone
  rw [signal_time]

theorem Sound.floor_time (a' : a.Sound w) (t : K) (z : V) :
    a.floor (AxK.shiftT t z) = a.floor z := by
  unfold floor
  rw [radius_time, a'.off_time]

theorem Sound.scan_time [Request] [Design] (a' : a.Sound w) (t : K) (X θ : K) (z : V) :
    a.Scan X θ (AxK.shiftT t z) ↔ a.Scan X θ z := by
  unfold Scan
  rw [a'.level_time, a'.floor_time]

/-! ## Rotation invariance -/

section
open AxK (rot)
open ZoomCalc.K (sin cos)

variable (t : K)

theorem dot_rot (z v : V) :
    spatialPart (rot t z) ⬝ᵥ spatialPart (rot t v) = spatialPart z ⬝ᵥ spatialPart v := by
  simp only [dotProduct, Fin.sum_univ_three]
  change
    (cos t * z 1 - sin t * z 2) * (cos t * v 1 - sin t * v 2) +
    (sin t * z 1 + cos t * z 2) * (sin t * v 1 + cos t * v 2) + z 3 * v 3 =
    z 1 * v 1 + z 2 * v 2 + z 3 * v 3
  linear_combination (z 1 * v 1 + z 2 * v 2) * K.sin_sq_add_cos_sq t

theorem radius_rot (z : V) : radius (rot t z) = radius z :=
  congrArg Scalar.sqrt (dot_rot t z z)

theorem length_rot (v : V) :
    length (spatialPart (rot t v)) = length (spatialPart v) :=
  radius_rot t v

theorem pPhi_rot (z v : V) :
    pPhi (rot t z) (spatialPart (rot t v)) = pPhi z (spatialPart v) := by
  change
    (cos t * z 1 - sin t * z 2) * (sin t * v 1 + cos t * v 2) -
    (sin t * z 1 + cos t * z 2) * (cos t * v 1 - sin t * v 2) =
    z 1 * v 2 - z 2 * v 1
  linear_combination (z 1 * v 2 - z 2 * v 1) * K.sin_sq_add_cos_sq t

theorem signal_rot (a : Hall K) (t : K) (z v : V) :
    a.signal (rot t z) (spatialPart (rot t v)) = a.signal z (spatialPart v) := by
  simp only [signal, radial, inclination, R, pPhi_rot, dot_rot, length_rot, radius_rot]

theorem cone_rot (a : Hall K) (t : K) (μ : K) (z v : V) :
    a.Cone μ (rot t z) (spatialPart (rot t v)) ↔ a.Cone μ z (spatialPart v) := by
  unfold Cone
  rw [signal_rot]
  simp only [ne_eq, ← dotProduct_self_eq_zero, dot_rot]

theorem Sound.floor_rot (a' : a.Sound w) (t : K) (z : V) :
    a.floor (rot t z) = a.floor z := by
  unfold floor
  rw [radius_rot, a'.off_rot]

theorem Sound.scan_rot [Request] [Design] (a' : a.Sound w) (t : K) (X θ : K) (z : V) :
    a.Scan X θ (rot t z) ↔ a.Scan X θ z := by
  unfold Scan
  rw [a'.level_rot, a'.floor_rot]

end

/-! ## Comparing margins -/

namespace Margin

variable {X Y : K} {x y : ℝ} {θ φ : K}

/-- Width cost of the inner moving front. -/
@[expose] def cost [Request] [Design] (x : ℝ) : ℝ :=
  x * (2 * c 63)

/-- The addition to the arena outer boundary and cone width. -/
@[expose] noncomputable def extra (X θ : K) : K :=
  (2 - θ) / X

private theorem tiny {r s : K} (hr : High p r) (hs : Low p s) (pos : 0 < s) :
    r < s :=
  (le_abs_self r).trans_lt ((hr.abs_lt hs).trans_eq (abs_of_pos pos))

private theorem two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0)

private theorem million : ExactPrice 0 (1000000 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (1000000 : ℝ) ≠ 0)

variable (h : a.Margin X x)
include h

theorem extra_pos (hθ : θ < 2) : 0 < extra X θ :=
  div_pos (sub_pos.mpr hθ) h.X_pos

theorem extra_price (hθ : θ ∈ Set.Icc (-1) 2) : Price x (extra X θ) := by
  have lo : 0 ≤ 2 - θ := sub_nonneg.mpr hθ.2
  have hi : 2 - θ ≤ 3 := sub_le_iff_le_add.mpr (by linarith only [hθ.1])
  simpa only [sub_neg_eq_add, zero_add, extra] using ((Price.ofNat 3).of_le lo hi).div h.X_exact.low

theorem extra_low (hθ : θ ≤ 1) : Low x (extra X θ) := by
  have hi : Low 0 (2 - θ) := ExactPrice.one.low.of_abs_le
    (by rw [abs_one]; exact (show 1 ≤ 2 - θ by linarith only [hθ]).trans (le_abs_self _))
  simpa only [sub_neg_eq_add, zero_add, extra] using hi.div h.X_exact.price h.X_pos.ne'

theorem extra_gap (d : φ < θ) (lo : Low p (θ - φ)) :
    extra X θ < extra X φ ∧ Low (p + x) (extra X φ - extra X θ) := by
  refine ⟨div_lt_div_of_pos_right (sub_lt_sub_left d _) h.X_pos, ?_⟩
  rw [extra, extra, ← sub_div, sub_sub_sub_cancel_left]
  simpa only [sub_neg_eq_add] using lo.div h.X_exact.price h.X_pos.ne'

theorem extra_back (k : a.Margin Y y) (xy : x < y) (hφ : φ ≤ 1)
    (hθ : θ ∈ Set.Icc (-1) 2) : extra Y θ < extra X φ :=
  tiny ((k.extra_price hθ).high xy) (h.extra_low hφ)
    (h.extra_pos (hφ.trans_lt one_lt_two))

section Front

variable [Request] [Design]

theorem le_cost : x ≤ cost x := by
  apply le_mul_of_one_le_right h.x_pos.le
  have one : (1 : ℝ) ≤ c 63 := by exact_mod_cast c_pos (by decide : Slot.Coarse 63)
  exact one.trans (le_mul_of_one_le_left (zero_le_one.trans one) one_le_two)

theorem collar_pos : 0 < collar X :=
  pow_pos (inv_pos.mpr (pow_pos h.X_pos _)) _

theorem collar_exact : ExactPrice (cost x) (collar X) := by
  rw [show cost x = (↑(2 : ℕ)) * -(c 63 * -x) by unfold cost; ring]
  exact ((h.X_exact.pow _).inv).pow _

theorem front_pos (hθ : -1 ≤ θ) : 0 < front X θ :=
  mul_pos (by linarith only [hθ]) (div_pos h.collar_pos (by norm_num))

theorem front_exact (hθ : θ ∈ Set.Icc (-1) 2) : ExactPrice (cost x) (front X θ) := by
  have lo : (1/2 : K) ≤ 1 + θ/2 := by linarith only [hθ.1]
  have hi : 1 + θ/2 ≤ 2 := by linarith only [hθ.2]
  have base : ExactPrice 0 (1/2 : K) := by
    simpa only [sub_zero] using ExactPrice.one.div two
  have pos : 0 ≤ (1/2 : K) := by norm_num
  have c : ExactPrice 0 (1 + θ/2) := ⟨
    two.price.of_le (pos.trans lo) hi,
    base.low.of_abs_le ((abs_of_nonneg pos).le.trans (lo.trans (le_abs_self _)))⟩
  simpa only [sub_zero, zero_add, front] using c.mul (h.collar_exact.div million)

theorem front_gap (d : φ < θ) (lo : Low p (θ - φ)) :
    front X φ < front X θ ∧ Low (p + cost x) (front X θ - front X φ) := by
  refine ⟨mul_lt_mul_of_pos_right
    (by simpa only [add_lt_add_iff_left] using (div_lt_div_of_pos_right d zero_lt_two))
    (div_pos h.collar_pos (by norm_num)), ?_⟩
  rw [front, front, ← sub_mul, add_sub_add_left_eq_sub, ← sub_div]
  simpa only [sub_zero] using (lo.div two.price two.ne_zero).mul (h.collar_exact.div million).low

theorem front_back (k : a.Margin Y y) (xy : x < y)
    (hφ : φ ∈ Set.Icc (-1) 2) (hθ : θ ∈ Set.Icc (-1) 2) :
    front Y θ < front X φ := by
  have pc : (0 : ℝ) < c 63 := Nat.cast_pos.mpr (c_pos (by decide))
  have cc : cost x < cost y := mul_lt_mul_of_pos_right xy (mul_pos zero_lt_two pc)
  exact tiny ((k.front_exact hθ).price.high cc) (h.front_exact hφ).low (h.front_pos hφ.1)

theorem scan_radius (hθ : θ ∈ Set.Icc (-1) 2) (s : a.Scan X θ z) :
    2 < radius z ∧ radius z < 4 := by
  by_cases hm : a.lane = .main
  · have e := tiny ((h.extra_price hθ).high h.x_pos) ExactPrice.one.low zero_lt_one
    have hd : |radius z - 3| * 4 - 1 ≤ 1/20 + extra X θ :=
      (le_max_left _ _).trans (s.2 hm)
    have hr : |radius z - 3| < 1 := by linarith only [e, hd]
    rcases abs_lt.mp hr with ⟨hl,hu⟩
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  exact h.disk hm z ((h.front_pos hθ.1).trans_le s.1)

theorem scan_radius_exact (hθ : θ ∈ Set.Icc (-1) 2) (s : a.Scan X θ z) :
    ExactPrice 0 (radius z) :=
  have b := h.scan_radius hθ s
  ⟨(Price.ofNat 4).of_le (zero_le_two.trans b.1.le) b.2.le,
    two.low.of_abs_le ((abs_of_nonneg zero_le_two).le.trans (b.1.le.trans (le_abs_self _)))⟩

/-- In going back a year, check separately for shedding the inner band. -/
theorem scan_back (k : a.Margin Y y) (xy : x < y)
    (hφ : φ ≤ 1) (hθ : θ ∈ Set.Icc (-1) 2)
    (s : a.Scan Y θ z) (hl : front X φ ≤ a.level z) : a.Scan X φ z :=
  ⟨hl, fun hm => (s.2 hm).trans (add_le_add le_rfl (h.extra_back k xy hφ hθ).le)⟩

/-- Move the point, paying a margin of valuation at most `p`. -/
theorem scan_pay (hp : 0 ≤ p) (d : φ < θ) (lo : Low p (θ - φ))
    (s : a.Scan X θ z)
    (e : High (p + cost x + x) (z' - z)) : a.Scan X φ z' := by
  obtain ⟨q,hq,eq⟩ := e
  have ff : p + cost x < q - x := lt_sub_iff_add_lt.mpr hq
  have fx : p + x < q - x := (add_le_add le_rfl h.le_cost).trans_lt ff
  have base : x < q := sub_pos.mp ((add_nonneg hp h.x_pos.le).trans_lt fx)
  constructor
  · have gap := h.front_gap d lo
    have l := tiny ((h.level_lip base eq).sub_symm.high ff) gap.2 (sub_pos.mpr gap.1)
    linarith only [l, s.1]
  · intro hm
    have gap := h.extra_gap d lo
    have l := tiny ((h.floor_lip base eq).high fx) gap.2 (sub_pos.mpr gap.1)
    change _ ≤ 1/20 + extra X φ
    linarith only [l, show a.floor z ≤ 1/20 + extra X θ from s.2 hm]

theorem scan_move (d : φ < θ) (lo : Low 0 (θ - φ))
    (s : a.Scan X θ z)
    (e : High (cost x + x) (z' - z)) : a.Scan X φ z' :=
  h.scan_pay le_rfl d lo s (by rwa [zero_add])

end Front

theorem cone_back (k : a.Margin Y y) (xy : x < y)
    (hφ : φ ≤ 1) (hθ : θ ∈ Set.Icc (-1) 2)
    (s : a.Cone (a.coneWidth Y θ) z ξ) : a.Cone (a.coneWidth X φ) z ξ :=
  ⟨s.1, s.2.trans (add_le_add le_rfl (h.extra_back k xy hφ hθ).le)⟩

/-- Move on cotangent space, at the scale of a unit covector. -/
theorem cone_pay (hp : 0 ≤ p) (d : φ < θ) (lo : Low p (θ - φ))
    (s : a.Cone (a.coneWidth X θ) z ξ)
    (hz : ExactPrice 0 (radius z)) (he : ExactPrice 0 ξ)
    (e : High (p + 2*x) (z' - z))
    (g : High (p + 2*x) (ξ' - ξ)) : a.Cone (a.coneWidth X φ) z' ξ' := by
  have nn := add_nonneg hp (mul_nonneg zero_le_two h.x_pos.le)
  refine ⟨(stable he (g.mono nn)).ne_zero, ?_⟩
  obtain ⟨q,hq,eq⟩ := e
  obtain ⟨r,hr,gr⟩ := g
  have fw := lt_min hq hr
  have fx : p + x < min q r - x := by linarith only [fw]
  have gap := h.extra_gap d lo
  have l := tiny
    ((h.signal_lip (nn.trans_lt fw) hz he (eq.mono (min_le_left _ _))
      (gr.mono (min_le_right _ _))).high fx)
    gap.2 (sub_pos.mpr gap.1)
  change _ ≤ a.aperture + extra X φ
  linarith only [l, show a.signal z ξ ≤ a.aperture + extra X θ from s.2]

theorem cone_move (d : φ < θ) (lo : Low 0 (θ - φ))
    (s : a.Cone (a.coneWidth X θ) z ξ)
    (hz : ExactPrice 0 (radius z)) (he : ExactPrice 0 ξ)
    (e : High (2*x) (z' - z))
    (g : High (2*x) (ξ' - ξ)) : a.Cone (a.coneWidth X φ) z' ξ' :=
  h.cone_pay le_rfl d lo s hz he (by rwa [zero_add]) (by rwa [zero_add])

end Margin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall
