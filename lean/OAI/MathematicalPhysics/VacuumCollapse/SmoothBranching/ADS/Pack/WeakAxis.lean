module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.WeakRotation

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Axis estimates for the mixed angular kernel

* First, accuracy of a rescaled model with bent radii.
* Then separation for the rotation pairings in the kernel.
* In particular, control of the far axis contribution in one such model.
-/

/-!
# Radial models for the angular kernel

We make two changes to the kernel, at the cost of a Price 0 error
on the pairing of unit vectors:

* Drop the shift.
* Change the inverse square sine coefficient in the *difference*
  term of the radial kernel to the inverse square **radius**.

Either angular chart `bend` works. After rescaling by small η this
gives the model integral `koModel`, with its error paying two powers
of η without losses. This version of the radial comparison feeds
both weak and strong accuracy of ADS qpack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Auction

section
namespace Mixer.Bender
open ZoomCalc Set

variable [Zoom]

/-! ## Angle charts -/

section Speed
variable (k : Bool)

def width : K := if k then 4 else 2
def coord (x : K) := x * (width k)⁻¹
def speed (x : K) := (1 + coord k x ^ 2)⁻¹

theorem bend_eq (x : K) : bend k x = ∫ᶻ t in 0..x, speed k t := by
  simp only [bend, speed, coord, width, div_eq_mul_inv]

theorem exact_width : ExactPrice 0 (width k) := by
  unfold width; split <;> zprice []

private theorem pos_den (x : K) : 0 < 1 + coord k x ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

theorem speed_pos (x : K) : 0 < speed k x := inv_pos.mpr (pos_den k x)

theorem speed_le_one (x : K) : speed k x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem lifts_coord : Lifts (coord k) := LiftsOn.id.mul (.const _)

theorem lifts_speed : Lifts (speed k) :=
  ((LiftsOn.const _).add ((lifts_coord k).pow _)).inv (fun _ _ => (pos_den k _).ne')

theorem hol_speed [ArcTheory] (x : K) : Hol (speed k) (disc 0 x) := by
  obtain ⟨p,h⟩ := exists_exact (a := ((1 : K), coord k x)) (by simp)
  have l : p ≤ 0 := h.price.1.le ExactPrice.one.low
  have hc : Hol (coord k) (disc 0 x) := Hol.id.mul (.const _)
  refine ((Hol.const _).add (hc.pow _)).inv (p := p+p) ?_
  intro y hy
  have hy' : High 0 (coord k y - coord k x) := by
    rw [coord, coord, ← sub_mul]
    simpa using (show High 0 (y-x) from hy).mul_price (exact_width k).inv.price
  have e : ExactPrice p ((1 : K), coord k y) := by
    simpa [add_comm] using h.add (High.zero.pair (hy'.mono l))
  rw [show 1 + coord k y ^ 2 = pairZ ((1 : K), coord k y) (1, coord k y)
    by simp [pairZ_prod, pairZ_k, sq]]
  exact ⟨price_pairZ_self.mpr e.price, low_pairZ_self.mpr e.low⟩

variable [IntegrationTheory]

theorem dif_bend (x : K) : HasDifZ (bend k) x 1 (speed k x) := by
  rw [funext (bend_eq k)]
  exact hasDifZ_primitive (lifts_speed k) (subset_univ _) .univ

theorem lifts_bend : Lifts (bend k) := by
  rw [funext (bend_eq k)]
  exact liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post (lifts_speed k))

theorem regular_bend [ArcTheory] : RegularZ 0 (bend k) univ := by
  refine ⟨(lifts_bend k).mono (subset_univ _), fun x _ => ?_⟩
  rw [funext (bend_eq k)]
  intro g ag hg
  apply arc_boxZ (.const 0) ag (fun _ _ => (lifts_speed k).mono (subset_univ _))
  intro y hy
  change Arc (fun t => speed k (0 + (g t - 0)*y))
  simp only [sub_zero, zero_add]
  apply (hol_speed k (x*y)).arc (ag.mul (.const _))
  intro t ht
  rw [unitZ_set_k] at hy
  have py := Price.one.of_le hy.1 hy.2
  change High 0 (g t * y - x*y)
  rw [← sub_mul]
  simpa using (show High 0 (g t - x) from hg ht).mul_price py

theorem bend_unit (x : K) : bend k x = x • ∫ᶻ t, speed k (x*t) ∂unitZ := by
  rw [bend_eq, boxZ_eq_unitZ ((lifts_speed k).mono (subset_univ _)), Cart.content_k]
  change _ • (∫ᶻ t, speed k (0 + (x-0)*t) ∂unitZ) = _
  simp

theorem bend_zero : bend k 0 = 0 := by rw [bend_unit, zero_smul]

theorem bend_neg (x : K) : bend k (-x) = -bend k x := by
  rw [bend_unit, bend_unit]
  simp [speed, coord]

private theorem secant (x y : K) :
    ∃ z ∈ uIcc y x, bend k x - bend k y = speed k z * (x-y) := by
  rcases lt_trichotomy y x with h | rfl | h
  · obtain ⟨z,hz,e⟩ := mean_valueZ h ((lifts_bend k).mono (subset_univ _))
      (fun _ _ => dif_bend k _)
    rw [uIcc_of_le h.le]
    exact ⟨_,Ioo_subset_Icc_self hz,e⟩
  · exact ⟨_,left_mem_uIcc,by simp⟩
  · obtain ⟨z,hz,e⟩ := mean_valueZ h ((lifts_bend k).mono (subset_univ _))
      (fun _ _ => dif_bend k _)
    rw [uIcc_of_ge h.le]
    exact ⟨_,Ioo_subset_Icc_self hz,by rw [← neg_sub y x, mul_neg, ← e, neg_sub]⟩

theorem bend_mono : StrictMono (bend k) := by
  intro x y h
  obtain ⟨z,_,e⟩ := secant k y x
  rw [← sub_pos, e]
  exact mul_pos (speed_pos k z) (sub_pos.mpr h)

theorem bend_lip (x y : K) : |bend k x - bend k y| ≤ |x-y| := by
  obtain ⟨z,_,e⟩ := secant k x y
  rw [e, abs_mul, abs_of_pos (speed_pos ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) (speed_le_one ..)

theorem bend_error {p : ℝ} {x : K} (h : Price p x) :
    Price (3*p) (bend k x - x) := by
  obtain ⟨z,hz,e⟩ := secant k x 0
  rw [bend_zero, sub_zero, sub_zero] at e
  have pz : Price p z := by
    refine h.of_abs_le (abs_le.mpr ⟨?_,?_⟩)
    · exact (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le x)).trans hz.1
    · exact hz.2.trans (max_le (abs_nonneg _) (le_abs_self _))
  have ps := Price.one.of_le (speed_pos k z).le (speed_le_one ..)
  rw [e, show speed k z * x - x = -(speed k z * coord k z ^ 2 * x) by
    rw [speed]
    field_simp [(pos_den k z).ne']; ring]
  exact ((ps.mul ((pz.mul (exact_width k).inv.price).pow 2)).mul h).neg.mono (by aprice [])

end Speed

section Tangent
variable [IntegrationTheory] [ElemTheory] (k : Bool)

/-- The tangent relation. The square of its error, weighted by
the speed, has zero derivative. -/
theorem tangent (x : K) :
    K.sin (bend k x / width k) = coord k x * K.cos (bend k x / width k) := by
  let r := (width k)⁻¹
  let t := coord k
  let a y := bend k y * r
  let e y := K.sin (a y) - t y * K.cos (a y)
  let w y := e y ^ 2 / (1 + t y ^ 2)
  have nz y : 1 + t y ^ 2 ≠ 0 := (pos_den k y).ne'

  have dw y : HasDifZ w y 1 0 := by
    have da : HasDifZ a y 1 (r / (1 + t y ^ 2)) :=
      ((dif_bend k y).mul (.const r)).congr_value (by rw [speed, mul_zero, add_zero, inv_mul_eq_div])
    have dt : HasDifZ t y 1 r :=
      (HasDifZ.id.mul (.const r)).congr_value (by simp)
    have de : HasDifZ e y 1 (r * t y * e y / (1 + t y ^ 2)) := by
      refine (da.sin.sub (dt.mul da.cos)).congr_value ?_
      unfold e
      field_simp [nz]
      ring
    refine ((de.pow 2).div ((HasDifZ.const 1).add (dt.pow 2)) (nz y)).congr_value ?_
    refine div_eq_zero_iff.mpr (.inl ?_)
    field_simp [nz]
    ring

  have lt : Lifts t := lifts_coord k
  have la : Lifts a := (lifts_bend k).mul (.const _)
  have lw : Lifts w :=
    ((la.sin.sub (lt.mul la.cos)).pow _).div ((LiftsOn.const 1).add (lt.pow _)) (fun y _ => nz y)
  have hw : w x = 0 := by
    rw [eq_of_hasDifZ_zero (a := 0) (lw.mono (subset_univ _)) (fun y _ => dw y)]
    simp [w,e,a,t,bend_zero,coord]
  have he : e x = 0 := by simpa [w, div_eq_zero_iff, nz] using hw
  rw [div_eq_mul_inv]
  exact sub_eq_zero.mp he

private theorem norm_eq (x : K) :
    (1 + coord k x ^ 2) * K.cos (bend k x / width k)^2 = 1 := by
  have h := K.sin_sq_add_cos_sq (bend k x / width k)
  rw [tangent, mul_pow] at h
  rwa [add_mul, one_mul, add_comm]

private theorem twice (x : K) {z : K} (hz : z = 2 * (bend k x / width k)) :
    K.sin z = 2 * coord k x / (1 + coord k x ^ 2) ∧
      K.cos z = (1 - coord k x ^ 2) / (1 + coord k x ^ 2) := by
  rw [hz, two_mul, K.sin_add, K.cos_add, tangent]
  constructor <;> rw [eq_div_iff (pos_den k x).ne']
  · linear_combination 2 * coord k x * norm_eq k x
  · linear_combination (1 - coord k x ^ 2) * norm_eq k x

theorem trig_false (x : K) :
    K.sin (bend false x) = x / (1 + (x/2)^2) ∧
    K.cos (bend false x) = (1 - (x/2)^2) / (1 + (x/2)^2) := by
  have h : bend false x = 2 * (bend false x / width false) := by simp [width]; ring
  rw [show x/2 = coord false x by rw [div_eq_mul_inv]; rfl]
  simpa only [show 2*coord false x = x by simp [coord, width]; ring] using twice false x h

theorem trig_true (x : K) :
    K.sin (bend true x / 2) = x/2 / (1 + (x/4)^2) ∧
    K.cos (bend true x / 2) = (1 - (x/4)^2) / (1 + (x/4)^2) := by
  have h : bend true x / 2 = 2 * (bend true x / width true) := by simp [width]; ring
  rw [show x/4 = coord true x by rw [div_eq_mul_inv]; rfl]
  simpa only [show 2*coord true x = x/2 by simp [coord,width]; ring] using twice true x h

theorem gap {x y : K} {p : ℝ} (px : Price 0 x) (py : Price 0 y)
    (h : Price p (K.sin ((bend false x - bend false y)/2))) : Price p (x-y) := by
  let c z := K.cos (bend false z / width false)
  let w z := (1 + coord false z ^ 2) * c z
  have pw {z} (hz : Price 0 z) : Price 0 (w z) := by
    unfold w c coord; zprice [hz, exact_width false]
  have wc z : w z * c z = 1 := by
    rw [show w z = _ from rfl, mul_assoc, ← sq]; exact norm_eq false z
  have e : K.sin ((bend false x - bend false y)/2) = (x-y)/2 * (c x * c y) := by
    rw [show (2 : K) = width false from rfl, sub_div, sub_eq_add_neg, K.sin_add,
      K.sin_neg, K.cos_neg, tangent, tangent]
    unfold c coord; ring
  rw [e] at h
  have k := ((Price.ofNat 2).mul ((pw px).mul (pw py))).mul h
  rwa [mul_mul_mul_comm (2 : K), mul_div_cancel₀ _ two_ne_zero,
    mul_mul_mul_comm (w x), wc, wc, mul_one, mul_one, add_zero, add_zero, zero_add] at k

end Tangent

/-! ## Endpoints -/

theorem abs_le_pi_sin {x : K} (h : |x| ≤ K.pi/2) : |x| ≤ K.pi/2 * |K.sin x| := by
  have p := Reads.pi_const.div (.ofNat 2) two_ne_zero
  have r := ((Reads.rep x).max p.neg).min p
  rw [max_eq_left (abs_le.mp h).1, min_eq_left (abs_le.mp h).2] at r
  refine r.abs.le (p.mul r.sin.abs) (.of_forall ?_)
  intro
  rw [← div_le_iff₀' (half_pos Real.pi_pos), div_eq_inv_mul, inv_div]
  exact Real.mul_abs_le_abs_sin (abs_le.mpr
    ⟨le_min (le_max_right ..) (neg_le_self (half_pos Real.pi_pos).le), min_le_right ..⟩)

private theorem stop_bounds (k : Bool) : 1 ≤ bendStop k ∧ bendStop k ≤ 2 := by
  unfold bendStop
  split
  · constructor <;> nlinarith only [K.sqrt_nonneg 2, K.sq_sqrt (show (0:K) ≤ 2 from zero_le_two)]
  · exact ⟨one_le_two, le_rfl⟩

theorem stop_pos (k : Bool) : 0 < bendStop k :=
  zero_lt_one.trans_le (stop_bounds k).1

theorem exact_stop (k : Bool) : ExactPrice 0 (bendStop k) :=
  ⟨(Price.ofNat 2).of_le (stop_pos k).le (stop_bounds k).2,
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one]; exact (stop_bounds k).1.trans (le_abs_self _))⟩

section
variable [IntegrationTheory] [ElemTheory]

private theorem cos_stop (k : Bool) : K.cos (bend k (bendStop k)) = 0 := by
  cases k
  · rw [(trig_false _).2]; norm_num [bendStop]
  · let x := bendStop true
    have h : 1 - (x/4)^2 = x/2 := by
      change 1 - ((4 * (K.sqrt 2-1))/4)^2 = (4 * (K.sqrt 2-1))/2
      linear_combination -K.sq_sqrt (show (0:K) ≤ 2 from zero_le_two)
    rw [← add_halves (bend true x), K.cos_add, (trig_true x).1, (trig_true x).2, h, sub_self]

theorem bend_stop (k : Bool) : bend k (bendStop k) = K.pi/2 := by
  let x := bend k (bendStop k)
  have lo : 0 ≤ x := (bend_zero k) ▸ (bend_mono k (stop_pos k)).le
  have hi : x ≤ K.pi := by
    have h := bend_lip k (bendStop k) 0
    rw [bend_zero, sub_zero, sub_zero, abs_of_nonneg lo, abs_of_pos (stop_pos k)] at h
    exact (h.trans (stop_bounds k).2).trans
      ((Reads.ofNat 2).le Reads.pi_const (.of_forall Real.two_le_pi))
  have l := abs_le_pi_sin (show |x - K.pi/2| ≤ K.pi/2 by
    rw [abs_le, sub_le_iff_le_add, add_halves, le_sub_iff_add_le, neg_add_cancel]; exact ⟨lo,hi⟩)
  have e : K.sin (x - K.pi/2) = 0 := by
    rw [sub_eq_add_neg, K.sin_add, K.cos_neg, K.cos_pi_div_two,
      show K.cos x = 0 from cos_stop k, mul_zero, zero_mul, zero_add]
  rwa [e, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at l

end

/-! ## Radial factors -/

section
variable {k : Bool} {x : K}

theorem price_angle (hx : x ∈ Icc 0 (bendStop k)) : Price 0 x :=
  (exact_stop k).price.of_le hx.1 hx.2

theorem low_den (hx : x ∈ Icc 0 (bendStop true)) : Low 0 (1-(x/4)^2) := by
  have h : (x/4)^2 ≤ ((2:K)/4)^2 :=
    pow_le_pow_left₀ (div_nonneg hx.1 (by norm_num))
      (div_le_div_of_nonneg_right (hx.2.trans (stop_bounds _).2) (by norm_num)) _
  have l : Low 0 (2⁻¹:K) := by zprice []
  refine l.of_abs_le ?_
  rw [abs_of_nonneg (by norm_num : (0:K) ≤ 2⁻¹)]
  exact (show (2⁻¹:K) ≤ 1-((2:K)/4)^2 by norm_num).trans
    ((sub_le_sub_left h 1).trans (le_abs_self _))

theorem price_jac (hx : x ∈ Icc 0 (bendStop k)) : Price 0 (bendJac k x) := by
  cases k
  · exact .one
  · change Price 0 ((1+(x/4)^2)/(1-(x/4)^2))
    zprice [price_angle hx, low_den hx]

theorem lifts_jac (k : Bool) : LiftsOn (bendJac k) (Icc 0 (bendStop k)) := by
  cases k
  · exact LiftsOn.const _
  · have t : LiftsOn (fun x => (x/(4 : K))^2) (Icc 0 (bendStop true)) :=
      (LiftsOn.id.div (.const _) (by intros; norm_num)).pow 2
    exact ((LiftsOn.const _).add t).div ((LiftsOn.const _).sub t)
      (fun _ hx => (low_den hx).ne_zero)

def ratio (k : Bool) (x : K) := (1 + coord k x ^ 2) * bendJac k x

theorem price_ratio (hx : x ∈ Icc 0 (bendStop k)) : Price 0 (ratio k x) := by
  unfold ratio coord
  zprice [price_angle hx, exact_width k, price_jac hx]

theorem speed_ratio (k : Bool) (x : K) : speed k x * ratio k x = bendJac k x :=
  inv_mul_cancel_left₀ (pos_den k x).ne' _

theorem ratio_sub (hx : x ∈ Icc 0 (bendStop k)) :
    ∃ c, Price 0 c ∧ ratio k x - 1 = x^2 * c := by
  cases k
  · refine ⟨4⁻¹, by zprice [], ?_⟩
    change (1 + (x * 2⁻¹)^2) * 1 - 1 = _
    ring
  · refine ⟨(3+(x/4)^2)/(1-(x/4)^2)/16,
      by zprice [price_angle hx, low_den hx], ?_⟩
    change (1+(x*4⁻¹)^2) * ((1+(x/4)^2)/(1-(x/4)^2)) - 1 = _
    generalize h : 1-(x/4)^2 = y
    have nz : y ≠ 0 := h ▸ (low_den hx).ne_zero
    field_simp
    rw [← h]
    ring

variable [IntegrationTheory] [ElemTheory]

theorem ratio_sin (hx : x ∈ Icc 0 (bendStop k)) :
    ratio k x * K.sin (bend k x) = x := by
  cases k
  · change (1 + (x*2⁻¹)^2) * 1 * _ = _
    rw [(trig_false x).1, div_eq_mul_inv x 2, mul_one]
    exact mul_div_cancel₀ _ (pos_den false x).ne'
  · have p : 1+(x/4)^2 ≠ 0 := by rw [div_eq_mul_inv]; exact (pos_den true x).ne'
    have n := (low_den hx).ne_zero
    change (1+(x*4⁻¹)^2) * ((1+(x/4)^2)/(1-(x/4)^2)) * _ = _
    rw [← add_halves (bend true x), K.sin_add, (trig_true x).1, (trig_true x).2,
      ← div_eq_mul_inv]
    generalize 1+(x/4)^2 = u at *
    generalize 1-(x/4)^2 = v at *
    field_simp
    ring

theorem laws [ArcTheory] : BendLaws where
  regular k := regular_bend k
  dif k x := by rw [div_eq_mul_inv]; exact dif_bend k x
  price_sub k _ _ _ h := h.of_abs_le (bend_lip k ..)
  price_error k _ _ h := bend_error k h
  zero k := bend_zero k
  neg k := bend_neg k
  mono k := bend_mono k
  stop := bend_stop
  pos := stop_pos
  exact_stop := exact_stop
  sin_false x := (trig_false x).1
  sin_true x := (trig_true x).1
  cos_true x := (trig_true x).2
  lifts_jac := lifts_jac

end

/-! ## One-dimensional substitution -/

section
variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem chain {f : K → K} {g : K → A} {x u : K} {v : A}
    (df : HasDifZ f x 1 u) (dg : HasDifZ g (f x) 1 v) :
    HasDifZ (fun x => g (f x)) x 1 (u • v) := by
  have l := df.limZ_value.sub (.const (f x))
  rw [sub_self] at l
  refine hasDifZ_iff_limZ.mpr ((df.limZ.smul (dg.limZ_slopeZ.comp l.tendsto)).congr ?_)
  refine .of_forall fun t => ?_
  beta_reduce
  rw [smul_eq_mul, mul_smul, smul_slopeZ, smul_eq_mul, mul_one, add_sub_cancel]

variable [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [IntegrationTheory]

theorem substitute {f : K → A} {g v : K → K} {a b : K}
    (hf : SmoothZ f (uIcc (g a) (g b)))
    (hg : LiftsOn g (uIcc a b)) (hv : LiftsOn v (uIcc a b))
    (m : MapsTo g (uIcc a b) (uIcc (g a) (g b)))
    (dif : ∀ x ∈ uIcc a b, HasDifZ g x 1 (v x)) :
    (∫ᶻ y in g a..g b, f y) = ∫ᶻ x in a..b, v x • f (g x) := by
  obtain ⟨r,hf⟩ := hf
  let F t := ∫ᶻ y in g a..t, f y
  have dF t (ht : t ∈ uIcc (g a) (g b)) : HasDifZ F t 1 (f t) :=
    hasDifZ_primitive hf.lifts
      ((uIcc_subset_uIcc left_mem_uIcc ht).trans subset_kThick)
      ⟨r, fun _ hz => ⟨_,ht,hz⟩⟩
  have lF : LiftsOn F (uIcc (g a) (g b)) := by
    refine liftsOn_boxZ (.const _) .id (hf.liftsOn.comp LiftsOn.id.snd ?_)
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    rw [boxZ_set_k] at hy
    exact uIcc_subset_uIcc left_mem_uIcc ht hy
  rw [integralZ_eq_sub lF hf.liftsOn
      (fun _ h => dF _ (uIoo_subset_uIcc_self h)),
    integralZ_eq_sub (lF.comp hg m) (hv.smul (hf.liftsOn.comp hg m))]
  intro x hx
  have h := uIoo_subset_uIcc_self hx
  exact chain (dif x h) (dF _ (m h))

end

/-! ## Rescaling angle shells -/

def zoom (k : Bool) (η s : K) := bend k (η*s)
def rate (k : Bool) (η s : K) := η * speed k (η*s)

/-- Shell in rescaled radius. -/
def pull (k : Bool) (η : K) (G : K → K → KC) (s t : K) :=
  G (zoom k η s) (zoom k η t)

def EvenShell (G : K → K → KC) : Prop :=
  ∀ s t, G (-s) t = G s t ∧ G s (-t) = G s t

variable [IntegrationTheory] {G : K → K → KC}

section
variable (k : Bool) (η : K)

theorem lifts_zoom : Lifts (zoom k η) :=
  ((LiftsOn.const η).mul .id).post (lifts_bend k)

omit [IntegrationTheory] in
theorem lifts_rate : Lifts (rate k η) :=
  (LiftsOn.const _).mul (((LiftsOn.const η).mul .id).post (lifts_speed k))

theorem even_pull (he : EvenShell G) : EvenShell (pull k η G) := by
  intro s t
  simp only [pull, zoom, mul_neg, bend_neg]
  exact he _ _

theorem smooth_pull [ArcTheory] (hs : SmoothZ (Function.uncurry G) univ) :
    SmoothZ (Function.uncurry (pull k η G)) univ := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨c,hc⟩ := exists_price η
  let r := max 0 p - c
  have high {u v} (h : High r (u-v)) : High (max 0 p) (η*u - η*v) := by
    rw [← mul_sub]
    exact (hc.mul_high h).mono (by unfold r; aprice [])
  have hol x : Hol (zoom k η) (disc r x) :=
    ((regular_bend k).hol _ (mem_univ (η*x))).comp
      ((Hol.const η).mul .id) (fun _ h => (high h).mono (le_max_left ..))
  have stay {u v} (h : High r (u-v)) : High p (zoom k η u - zoom k η v) :=
    ((high h).of_abs_le (bend_lip k ..)).mono (le_max_right ..)
  have l := lifts_zoom k η
  refine ⟨r, ?_, fun x _ => ?_⟩
  · exact ((LiftsOn.id.fst.post l).pair (LiftsOn.id.snd.post l)).post hp.liftsOn
  · change Hol _ (disc r x)
    apply (hp.hol (zoom k η x.1, zoom k η x.2) trivial).comp
      (((hol x.1).comp Hol.id.fst (fun _ h => h.fst)).pair
       ((hol x.2).comp Hol.id.snd (fun _ h => h.snd)))
    intro y hy
    exact (stay hy.fst).pair (stay hy.snd)

theorem zoom_zero : zoom k η 0 = 0 := by rw [zoom, mul_zero, bend_zero]

theorem zoom_dif (s : K) : HasDifZ (zoom k η) s 1 (rate k η s) :=
  have h : HasDifZ (fun t => η*t) s 1 η :=
    ((HasDifZ.const η).mul .id).congr_value (by simp)
  chain (g := bend k) (f := fun t => η*t) h (dif_bend k (η*s))

omit [IntegrationTheory] in
theorem rate_zero : rate k η 0 = η := by simp [rate, speed, coord]

omit [IntegrationTheory] in
private theorem rate_dif_zero : HasDifZ (rate k η) 0 1 0 := by
  have t := ((HasDifZ.const η).mul (HasDifZ.id (x := 0) (v := 1))).mul
    (.const (width k)⁻¹)
  exact ((HasDifZ.const η).mul (((HasDifZ.const 1).add (t.pow 2)).inv (by simp)))
    |>.congr_value (by simp)

end

theorem second_pull [ArcTheory] {f : K → KC} (hf : ∀ x, HolAt f x) (k : Bool) (η : K) :
    iterZ 2 (fun t => f (zoom k η t)) 0 1 = η^2 • iterZ 2 f 0 1 := by
  let f' x := difZ f x 1
  have first t : difZ (fun y => f (zoom k η y)) t 1 = rate k η t • f' (zoom k η t) :=
    (chain (zoom_dif k η t) ((hf _).hasDifZ 1)).difZ
  have hf' x : HolAt f' x :=
    let ⟨_,h⟩ := hf x
    ⟨_,h.hol_difZ_const (.disc ..) 1⟩
  change difZ (fun t => difZ (fun y => f (zoom k η y)) t 1) 0 1 =
    η^2 • difZ f' 0 1
  simp_rw [first]
  rw [((rate_dif_zero k η).smul (chain (zoom_dif k η 0) ((hf' _).hasDifZ 1))).difZ,
    rate_zero, zoom_zero, zero_smul, zero_add, smul_smul, sq]

/-! ## Error estimate -/

variable [ElemTheory] [ArcTheory]
variable {k : Bool} {η s : K} {E m : ℝ}

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
private theorem cancel {v r j a b : K} (hs : s ≠ 0) (h : s * (r * v) = j)
    (lap diff : KC) :
    s • (η^2 • r • v • ((-2:K) • lap - a • diff) -
      j • s⁻¹ • ((-2:K) • (η^2 • lap) - b • diff)) =
      j • (b - η^2*a) • diff := by
  rw [smul_sub, smul_comm s (η^2), smul_comm s j, smul_inv_smul₀ hs,
    smul_smul r v, smul_smul s, h, smul_comm _ j, ← smul_sub]
  rw [smul_sub (η^2), smul_comm _ (-2:K), sub_sub_sub_cancel_left,
    smul_smul, ← sub_smul]

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
private theorem jac_eq {w : K} (hsin : w ≠ 0)
    (h : ratio k (η*s) * w = η*s) :
    s * (rate k η s * w⁻¹) = bendJac k (η*s) := by
  rw [rate, ← speed_ratio, show ratio k (η*s) = η*s*w⁻¹ from
    (eq_div_iff hsin).mpr h |>.trans (div_eq_mul_inv ..)]
  ring

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
private theorem price_invSquare (pη : Price E η) (hs : s ≠ 0)
    (hx : η*s ∈ Icc 0 (bendStop k))
    {w : K} (hw : w ≠ 0) (h : ratio k (η*s) * w = η*s) :
    Price (2*E) (4/s^2 - η^2*(4/w^2)) := by
  obtain ⟨c,pc,eq⟩ := ratio_sub hx
  let r := ratio k (η*s)
  have e : 4/s^2 - η^2*(4/w^2) = -4*(r+1)*c*η^2 := calc
    _ = 4/s^2 * (1 - r^2) := by
      rw [show r = η*s/w from (eq_div_iff hw).mpr h]; field_simp
    _ = _ := by rw [show 1-r^2 = -(r-1)*(r+1) by ring, eq]; field_simp
  rw [e]
  unfold r
  zprice [price_ratio hx, pη, pc]

/-- One-axis difference: cancellation of the full transverse Laplacian. -/
private theorem price_axis (pη : Price E η) (hη : 0 < η)
    (hx : η*s ∈ Icc 0 (bendStop k))
    (hG : ∀ t x, HolAt (G t) x) (pG : ∀ t x, Price m (G t x)) :
    Price (2*E + m) (s • (η^2 • rate k η s • koFog G (zoom k η s) -
      bendJac k (η*s) • fog (pull k η G) s)) := by
  rcases eq_or_ne s 0 with rfl|hs
  · rw [zero_smul]; exact Price.zero
  let t := zoom k η s
  have h : ratio k (η*s) * K.sin t = η*s := ratio_sin hx
  have hw : K.sin t ≠ 0 := right_ne_zero_of_mul (h.trans_ne (mul_ne_zero hη.ne' hs))
  have lap : iterZ 2 (pull k η G s) 0 1 = η^2 • iterZ 2 (G t) 0 1 :=
    second_pull (hG t) k η
  rw [koFog, fog, lap, pull, pull, zoom_zero, cancel hs (jac_eq hw h)]
  rw [← zero_add (2*E+m)]
  exact (price_jac hx).smul
    ((price_invSquare pη hs hx hw h).smul ((pG t 0).sub (pG t t)))

private theorem price_both (pη : Price E η) (hη : 0 < η)
    (hx : η*s ∈ Icc 0 (bendStop k))
    (hG : SmoothZ (Function.uncurry G) univ) (pG : ∀ t x, Price m (G t x)) :
    Price (2*E + m) (s • (η^2 • rate k η s • koOp G (zoom k η s) -
      bendJac k (η*s) • haze (pull k η G) s)) := by
  obtain ⟨q,hq⟩ := hG
  have hg (t x) := hq.hol (t,x) trivial
  have h₁ t x : HolAt (G t) x :=
    ⟨q,(hg t x).comp ((Hol.const _).pair .id)
      (fun _ h => (show High q (t-t) by simp).pair h)⟩
  have h₂ t x : HolAt (Function.swap G t) x :=
    ⟨q,(hg x t).comp (Hol.id.pair (.const _))
      (fun _ h => h.pair (show High q (t-t) by simp))⟩
  have h := (price_axis pη hη hx h₁ pG).add
    (price_axis pη hη hx h₂ (fun _ _ => pG _ _))
  rw [← smul_add, ← add_sub_add_comm] at h
  rw [koOp, haze, smul_comm (rate k η s) (2⁻¹:K), smul_comm _ (2⁻¹:K),
    smul_comm (bendJac k (η*s)) (2⁻¹:K), ← smul_sub, smul_comm]
  rw [← zero_add (2*E + m)]
  apply Price.smul (by zprice [])
  rw [smul_add, smul_add, smul_add]
  exact h

variable [GenericTheory]

private theorem price_integral (k : Bool) (pη : Price E η) (hη : 0 < η)
    (hG : SmoothZ (Function.uncurry G) univ) (pG : ∀ t x, Price m (G t x))
    (hk : SmoothZ (koOp G) (Icc 0 (K.pi/2))) (hl : Lifts (haze (pull k η G))) :
    Price (2*E + m)
      (η^2 • (∫ᶻ θ in 0..K.pi/2, koOp G θ) -
        ∫ᶻ s in 0..bendStop k/η, bendJac k (η*s) • haze (pull k η G) s) := by
  let L := bendStop k / η
  have pn : 0 ≤ K.pi/2 := half_pos K.pi_pos |>.le
  have l : 0 ≤ L := (div_pos (stop_pos k) hη).le
  have bound : MapsTo (fun s => η*s) (uIcc 0 L) (Icc 0 (bendStop k)) := by
    rw [uIcc_of_le l]
    exact fun _ hs => ⟨mul_nonneg hη.le hs.1, (le_div_iff₀' hη).mp hs.2⟩
  have map : MapsTo (zoom k η) (uIcc 0 L) (Icc 0 (K.pi/2)) := by
    intro s hs
    obtain ⟨a,b⟩ := bound hs
    exact ⟨(bend_zero k).symm.trans_le ((bend_mono k).monotone a),
      ((bend_mono k).monotone b).trans_eq (bend_stop k)⟩
  have top : zoom k η L = K.pi/2 := by
    rw [zoom, mul_div_cancel₀ _ hη.ne', bend_stop]

  have cov := substitute (a := 0) (b := L) (g := zoom k η) (v := rate k η) (f := koOp G)
  rw [zoom_zero, top, uIcc_of_le pn] at cov
  have lz := (lifts_zoom k η).mono (subset_univ (uIcc 0 L))
  have lr := (lifts_rate k η).mono (subset_univ (uIcc 0 L))
  rw [cov hk lz lr map (fun x _ => zoom_dif k η x), ← integralZ_smul, ← integralZ_sub]
  refine price_logMeasure le_rfl l ?_ (fun _ hs => price_both pη hη (bound hs) hG pG)
  exact ((LiftsOn.const _).smul (lr.smul (hk.liftsOn.comp lz map))).sub
    (((lifts_jac k).comp ((LiftsOn.const η).mul .id) bound).smul (hl.mono (subset_univ _)))

theorem price_sub [KIPTheory] (laws : KoLaws)
    {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
    {m n : ℝ} (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (k : Bool) {c : K} (hη : 0 < η) (pη : Price E η) (pc : Price 0 c)
    (l : Lifts (haze (bent k η a b))) :
    Price (2*E+m+n) (η^2 • koKip c a b - koModel k η a b) := by
  rw [add_assoc, koKip, smul_add, add_sub_assoc]
  refine Price.add ?_
    (price_integral k pη hη (laws.smooth_mixShell ha hb) (laws.price_mixShell ha hb pa pb)
      (laws.smooth_kernel ha hb) l)
  have h := hb.integrableZ.price_kip2 ha.integrableZ pb pa
  exact ((pη.pow 2).smul (pc.smul h)).mono (by aprice [])

end Mixer.Bender
end

/-!
# Separation by mixers

Working in K phase space, we get *exact* disjointness on the nose.
`Shadow`: phase support notion for superpositions. Uses covariance,
tensor product and Moyal. Main applications for ADS qpack:

* `Scene.raw_far`, `Scene.raw_near`: in a far axis tube the folded
  shell has no meeting; near the origin we can retain only matching terms.
  Used for weak accuracy.
* `Tail.axis`: average rotations on an axis tail and use self-decorrelation
  of chart input to gain against arbitrary tests. Used for strong accuracy.

-/

namespace Weak
open ZoomCalc

variable [Zoom]

/-! ## Geometry of a possible overlap

Meetings are tested in the wall phase space. Equations are exact there (not
just through the width ratio). We need these three facts:

* On a mixing axis, in a matched configuration, a meeting forces a very small sine.
* Near a far-axis point (both half sine and half cosine not too small), there
  is no meeting at all for any arrangement of the two charts.
* Near the origin of mixing angles, a meeting cannot involve exchange or reflection
  of the fast leg, or widely separated midpoints for that leg.

Here and below use "fast" for a chart whose installation has smaller (or equal)
width, in the price sense.
-/

/-- Two charts. -/
structure Scene where
  (p U V : ℝ)
  (q r u v : K)
  hp : 0 < p
  hu : Narrow (10^6*p) U u
  hv : Narrow (10^6*p) V v
  across : Across p q r

namespace Scene
variable (S : Scene)

/-- Upper bound on the size of a phase center. -/
abbrev rough := -(max S.U S.V) / 2 - 2*S.p

/-- Lower bound on size, for the fast ket on a cap. -/
abbrev large := 2*S.p - max S.U S.V / 2

/-- Upper bound for the transverse coordinate, either chart. -/
abbrev thin := min S.U S.V / 2 - 2*S.p

/-- Valuation of √(uv). -/
abbrev E := (S.U + S.V)/2

/-- Valuation at a cutoff angle, to separate near and far. -/
abbrev cut := 100*S.p

theorem room : 0 < S.p ∧ 10^6*S.p ≤ S.U ∧ 10^6*S.p ≤ S.V :=
  ⟨S.hp, S.hu.width, S.hv.width⟩

/-- Phase box about a broad plane. -/
structure Box (q : K) (b : Bool) (X : Zond) : Prop where
  price : Price S.rough X
  tube : BroadTube q b S.thin X

variable {S} {q : K} {b : Bool} {X : Zond}

theorem Box.flip (h : S.Box q b X) : S.Box q (!b) (twFlip X) :=
  ⟨kOrth_twFlip.price_iff.mpr h.price, h.tube.flip⟩

theorem left (h : Price (-(2*S.p)) X) :
    S.Box S.q false (twChart S.q S.u X) :=
  ⟨(price_twChart S.hu.pos.le S.hu.exactPrice (by aprice [S.room]) h _).mono (by aprice []),
    (broadTube_twChart S.hu.pos.le S.hu.exactPrice h.2 _).mono (by aprice [])⟩

theorem right (h : Price (-(2*S.p)) X) :
    S.Box S.r false (twChart S.r S.v X) :=
  ⟨(price_twChart S.hv.pos.le S.hv.exactPrice (by aprice [S.room]) h _).mono (by aprice []),
    (broadTube_twChart S.hv.pos.le S.hv.exactPrice h.2 _).mono (by aprice [])⟩

theorem large_left (hu : S.V ≤ S.U) (h : Low (2*S.p) X.1) :
    Low S.large (twChart S.q S.u X) := by
  rw [large, max_eq_left hu]
  exact low_twChart S.hu.pos.le S.hu.exactPrice h _

theorem large_right (hv : S.U ≤ S.V) (h : Low (2*S.p) X.1) :
    Low S.large (twChart S.r S.v X) := by
  rw [large, max_eq_right hv]
  exact low_twChart S.hv.pos.le S.hv.exactPrice h _

end Scene

/-! ### The transverse projection trick -/

/-- If `s X + c Y` is near a broad plane over the second chart, and the `c Y`
term is too, then transversality makes `s X` itself tiny. -/
private theorem project {q r s : K} {p t : ℝ} {b d : Bool} {X Y : Zond}
    (hs : Price 0 s) (ac : Across p q r) (hx : BroadTube q b t X)
    (hy : BroadTube r d t Y) (hy' : BroadTube r d t (s • X + Y)) :
    Price (t-p) (s • X) :=
  (hx.scale hs).across (by simpa only [add_sub_cancel_right] using hy'.sub hy) ac

namespace Scene
variable {S : Scene} {c s : K} {a b d e : Bool} {X Y : Zond}

/-- Matched axes. -/
private theorem matched (hc : Price 0 c) (hs : Price 0 s)
    (hs' : Low (S.E - 100*S.p) s)
    (hx : BroadTube S.q b S.thin X) (hy : BroadTube S.r d S.thin Y)
    (hx' : BroadTube S.q b S.thin ((-s) • Y + c • X))
    (hy' : BroadTube S.r d S.thin (s • X + c • Y))
    (large : Low S.large X ∨ Low S.large Y) : False := by
  rcases large with low|low
  · exact hs'.smul low ((project hs S.across hx (hy.scale hc) hy').high (by aprice [S.hp]))
  · exact hs'.neg.smul low
      ((project hs.neg S.across.symm hy (hx.scale hc) hx').high (by aprice [S.hp]))

private theorem turn_dot :
    pairZ X ((-s) • Y + c • X) + pairZ Y (s • X + c • Y) =
      c * pairZ (X,Y) (X,Y) := by
  simp only [pairZ_add_right, pairZ_smul_right, pairZ_prod (X,Y)]
  rw [pairZ_comm X Y]
  ring

private theorem price_turn {w : ℝ}
    (hs : Price 0 s) (hc : Price 0 c) (hx : Price w X) (hy : Price w Y) :
    Price w (s • X + c • Y) :=
  zero_add w ▸ (hs.smul hx).add (hc.smul hy)

/-- Far-axis obstruction. The equations have been rephased to take the form
`X' = c X - s Y, Y' = s X + c Y`. -/
private theorem far_turn (hc : Price 0 c) (hs : Price 0 s)
    (hc' : Low S.cut c) (hs' : Low S.cut s)
    (hx : S.Box S.q a X) (hy : S.Box S.r b Y)
    (large : Low S.large X)
    (hx' : BroadTube S.q d S.thin ((-s) • Y + c • X))
    (hy' : BroadTube S.r e S.thin (s • X + c • Y)) : False := by
  have lb := hs'.smul large
  by_cases be : b = e
  · subst e
    exact lb ((project hs S.across hx.tube (hy.tube.scale hc) hy').high (by aprice [S.room]))
  by_cases ad : a = d
  · subst d
    -- First pair matches; Y itself is tiny.
    let t := -S.cut + (S.thin - S.p)
    have t_le : t ≤ S.thin := by unfold t; aprice [S.hp]
    have yy : Price t Y := by
      have g := project hs.neg S.across.symm hy.tube (hx.tube.scale hc) hx'
      have l := hs'.neg.inv.smul g
      rwa [inv_smul_smul₀ hs'.neg.ne_zero] at l
    have g := project hs S.across (hx.tube.mono t_le) ((BroadTube.of_price yy).scale hc)
      (hy'.mono t_le)
    exact lb (g.high (by unfold t; aprice [S.room]))
  -- Both pairs on opposite planes. Orthogonality instead of transversality.
  have toggle (u v : Bool) : u ≠ v → v = !u := by cases u <;> cases v <;> simp
  rw [toggle _ _ ad] at hx'
  rw [toggle _ _ be] at hy'
  have xx := hx.tube.price_pairZ hx' hx.price (price_turn hs.neg hc hy.price hx.price)
  have yy := hy.tube.price_pairZ hy' hy.price (price_turn hs hc hx.price hy.price)
  have l : Low S.large (X,Y) := fun h => large h.fst
  have g := hc'.mul (low_pairZ_self.mpr l)
  rw [← turn_dot (s := s)] at g
  exact g ((xx.add yy).high (by aprice [S.room]))

end Scene

/-! ### Two-axis geometry -/

abbrev PhasePair := Zond × Zond

/-- Phase choice on the second leg, so as to have a *real* rotation. -/
def dress (d : Bool) (φ : K) (Y : Zond) : Zond :=
  twPhase (if d then φ else -φ) (if d then twFlip Y else Y)

theorem orth_dress (d : Bool) (φ : K) : KOrth (dress d φ) := by
  cases d
  · exact kOrth_twPhase _
  · exact (kOrth_twPhase _).comp kOrth_twFlip

theorem tube_dress {p : ℝ} {q : K} {b : Bool} {Y : Zond}
    (h : BroadTube q b p Y) (d : Bool) (φ : K) :
    BroadTube q (if d then !b else b) p (dress d φ Y) := by
  cases d
  · exact h.phase _
  · exact h.flip.phase _

/-- Phase pair turned along one axis. -/
structure Turns (θ : K) (v w : PhasePair) (d : Bool) (φ : K) : Prop where
  first : w.1 = (-K.sin (θ/2)) • dress d φ v.2 + K.cos (θ/2) • v.1
  second : dress d φ w.2 = K.sin (θ/2) • v.1 + K.cos (θ/2) • dress d φ v.2

/-- Small-angle hypothesis, stated for the matrix entries. -/
def Little (p : ℝ) (θ : K) : Prop :=
  Price p (K.sin (θ/2)) ∧ Price p (K.cos (θ/2)-1)

def Big (p : ℝ) (θ : K) : Prop :=
  Low p (K.sin (θ/2)) ∧ Low p (K.cos (θ/2))

variable {θ τ φ ψ : K} {p r : ℝ} {d d' : Bool} {v w u : PhasePair}

theorem Little.neg (h : Little p θ) : Little p (-θ) := by
  rw [Little, neg_div, K.sin_neg, K.cos_neg]; exact ⟨h.1.neg, h.2⟩

theorem Big.neg (h : Big p θ) : Big p (-θ) := by
  rw [Big, neg_div, K.sin_neg, K.cos_neg]; exact ⟨h.1.neg, h.2⟩

theorem Turns.price (h : Turns θ v w d φ) (hv : Price r v) : Price r w := by
  have a := (orth_dress d φ).price_iff.mpr hv.2
  constructor
  · rw [h.first]
    exact Scene.price_turn (Price.sin _).neg (Price.cos _) a hv.1
  · rw [← (orth_dress d φ).price_iff, h.second]
    exact Scene.price_turn (Price.sin _) (Price.cos _) hv.1 a

theorem Turns.close (h : Turns θ v w d φ) (hv : Price r v)
    (hθ : Little p θ) : Price (p+r) (w-v) := by
  have sub_one_smul (c : K) (X : Zond) : (c - 1) • X = c • X - X := by
    rw [sub_smul, one_smul]
  have a := (orth_dress d φ).price_iff.mpr hv.2
  constructor
  · change Price _ (w.1-v.1)
    rw [h.first, add_sub_assoc, ← sub_one_smul]
    exact (hθ.1.neg.smul a).add (hθ.2.smul hv.1)
  · change Price _ (w.2-v.2)
    rw [← (orth_dress d φ).price_iff, (orth_dress d φ).linear.map_sub, h.second,
      add_sub_assoc, ← sub_one_smul]
    exact (hθ.1.smul hv.1).add (hθ.2.smul a)

theorem Turns.zero (h : Turns 0 v w d φ) : w = v := by
  apply Prod.ext
  · simpa using h.first
  · apply (orth_dress d φ).bijective.1
    simpa using h.second

namespace Scene
variable {S : Scene} {a b i j : Bool}

/-- Matched sheet obstruction (angle between rotations). -/
theorem no_turn (t : Turns θ v w d φ)
    (hx : S.Box S.q a v.1) (hy : S.Box S.r b v.2)
    (hx' : S.Box S.q a w.1) (hy' : S.Box S.r b w.2)
    (large : Low S.large v.1 ∨ Low S.large v.2)
    (far : Low (S.E - 100*S.p) (K.sin (θ/2))) : False := by
  have g := tube_dress hy'.tube d φ
  rw [t.second] at g
  have f := hx'.tube
  rw [t.first] at f
  exact matched (Price.cos _) (Price.sin _) far hx.tube (tube_dress hy.tube d φ) f g
    (large.imp_right (orth_dress d φ).low_iff.mpr)

/-- Either arrangement of charts, no constraint on reflection. -/
def Fits (S : Scene) (w : PhasePair) : Prop :=
  ∃ i j, (BroadTube S.q i S.thin w.1 ∧ BroadTube S.r j S.thin w.2) ∨
    (BroadTube S.r i S.thin w.1 ∧ BroadTube S.q j S.thin w.2)

private theorem Fits.close (h : S.Fits u) (c : Price S.thin (u-w)) : S.Fits w := by
  have g {q b X Y} (t : BroadTube q b S.thin X) (p : Price S.thin (X-Y)) :
      BroadTube q b S.thin Y := by
    simpa only [sub_sub_cancel] using t.sub (BroadTube.of_price p)
  obtain ⟨i,j,h⟩ := h
  exact ⟨i, j, h.imp (fun a => ⟨g a.1 c.1,g a.2 c.2⟩) (fun a => ⟨g a.1 c.1,g a.2 c.2⟩)⟩

/-- No mixing near a far-axis point. -/
theorem no_far (t : Turns θ v w d φ) (t' : Turns τ w u d' ψ)
    (hx : S.Box S.q a v.1) (hy : S.Box S.r b v.2)
    (large : Low S.large v.1)
    (endval : S.Fits u)
    (far : Big S.cut θ) (small : Little S.E τ) : False := by
  have p : Price S.rough v := ⟨hx.price,hy.price⟩
  have h := endval.close ((t'.close (t.price p) small).mono (by aprice []))
  have dy : S.Box S.r (if d then !b else b) (dress d φ v.2) :=
    ⟨(orth_dress d φ).price_iff.mpr hy.price,tube_dress hy.tube d φ⟩
  obtain ⟨i,j,h⟩ := h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [t.first] at h₁
    have g := tube_dress h₂ d φ
    rw [t.second] at g
    exact far_turn (Price.cos _) (Price.sin _) far.2 far.1 hx dy large h₁ g
  · -- Exchange and negate one bra leg, reducing to the same obstruction.
    have g := tube_dress h₂ d φ
    refine far_turn (Price.sin _) (Price.cos _).neg far.1 far.2.neg hx dy large
      (d := (if d then !j else j)) (e := i) ?_ ?_
    · rwa [neg_neg, add_comm, ← t.second]
    · rw [t.first] at h₁
      simpa only [neg_add_rev, neg_smul, neg_neg] using h₁.neg

/-- Near the origin the first leg cannot move off its sheet, or by an
annulus gap. -/
theorem no_near (t : Turns θ v w d φ) (t' : Turns τ w u d' ψ)
    (hx : S.Box S.q a v.1) (hy : S.Box S.r b v.2)
    (large : Low S.large v.1)
    (bad : (∃ i, BroadTube S.r i S.thin u.1) ∨
      BroadTube S.q (!a) S.thin u.1 ∨
      Low S.large (v.1-u.1))
    (hθ : Little S.cut θ) (hτ : Little S.cut τ) : False := by
  have p : Price S.rough v := ⟨hx.price,hy.price⟩
  have c := (t'.close (t.price p) hτ).add (t.close p hθ)
  rw [sub_add_sub_cancel] at c
  have cc : Price (S.cut + S.rough) (v.1-u.1) :=
    (neg_sub u.1 v.1) ▸ (show Price _ (u.1-v.1) from c.1).neg
  have m : S.cut + S.rough ≤ S.thin := by aprice [S.room]
  have g {q i} (t : BroadTube q i S.thin u.1) :
      BroadTube q i (S.cut + S.rough) v.1 := by
    simpa only [sub_add_cancel] using (BroadTube.of_price cc).add (t.mono m)
  have fit := hx.tube.mono m
  rcases bad with ⟨i,h⟩|h|h
  · exact large ((fit.across (g h) S.across).high (by aprice [S.hp]))
  · exact large ((fit.opp (g h)).high (by aprice [S.hp]))
  · exact h (cc.high (by aprice [S.hp]))

end Scene

/-! ## Turns of phases -/

open Mixer Mixer.Sweep

/-- Two-particle phase, ordered position pair then momentum pair. -/
abbrev PairPS := Duo × Duo

def legs (v : PairPS) : PhasePair := (leg1 v, leg2 v)

def tilt (d : Bool) (θ φ : K) (v : PairPS) : PairPS :=
  (rotPt d θ φ v.1, rotPt d θ φ v.2)

theorem tilt_add (d : Bool) (θ τ φ : K) (v : PairPS) :
    tilt d (θ+τ) φ v = tilt d θ φ (tilt d τ φ v) :=
  Prod.ext (pt_add ..) (pt_add ..)

theorem tilt_neg (d : Bool) (θ φ : K) (v : PairPS) :
    tilt d (-θ) φ (tilt d θ φ v) = v := by
  rw [← tilt_add, neg_add_cancel, tilt, pt_zero, pt_zero]

theorem turns (d : Bool) (θ φ : K) (v : PairPS) :
    Turns θ (legs v) (legs (tilt d θ φ v)) d φ := by
  have dress_eq (z : Zond) : dress d φ z = (back d φ z.1, back d φ z.2) := by
    cases d <;> rfl
  constructor <;> simp only [dress_eq, tilt, legs, leg1, leg2, pt, rotJ_eq]
  · simp [add_comm]
  · simp [(kOrth_back d φ).linear.map_add, (kOrth_back d φ).linear.map_smul, back_arm, add_comm]

theorem turns_inv (d : Bool) (θ φ : K) (v : PairPS) :
    Turns (-θ) (legs (tilt d θ φ v)) (legs v) d φ := by
  simpa only [tilt_neg] using turns d (-θ) φ (tilt d θ φ v)

/-! ## Exact separation via diagonal Wigner

We use a phase support notion `Shadow`, adapted to superpositions: a packet
is supported in P if it's a sum of terms each with diagonal Wigner supported
in P. Thus e.g. a superposition of two opposite caps is supported in the union,
even though the *cross* Wigner can reach the origin. By Moyal, packets with
disjoint support are orthogonal.
-/

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]

inductive Shadow (P : A × A → Prop) : (A → KC) → Prop
  | pure {x} (soft : SoftZ x) (mem : ∀ v, kwig x x v ≠ 0 → P v) : Shadow P x
  | add {x y} (hx : Shadow P x) (hy : Shadow P y) : Shadow P (x+y)

namespace Shadow
variable {P Q : A × A → Prop} {x y : A → KC}

theorem mono (h : Shadow P x) (sub : ∀ v, P v → Q v) : Shadow Q x := by
  induction h with
  | pure soft mem => exact .pure soft (fun v hv => sub _ (mem _ hv))
  | add _ _ h k => exact .add h k

theorem smul (h : Shadow P x) (c : KC) : Shadow P (c • x) := by
  induction h with
  | pure soft mem =>
    exact .pure (soft.const_smul c) fun v hv => mem v fun e =>
      hv (by simp [kwig_smul_left, kwig_smul_right, e])
  | add _ _ h k => rw [smul_add]; exact .add h k

theorem real (h : Shadow P x) (c : K) : Shadow P (c • x) := by
  rw [← IsScalarTower.algebraMap_smul (A := KC)]
  exact h.smul _

theorem zero : Shadow P 0 := .pure SoftZ.zero (by simp)

theorem sum {ι : Type} (s : Finset ι) {f : ι → A → KC} (h : ∀ i, Shadow P (f i)) :
    Shadow P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact .add (h _) ih

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R] [PhaseTheory]

theorem comp (h : Shadow P x) {g : A → A} (hg : KOrth g) :
    Shadow (fun v => P (g v.1, g v.2)) (x ∘ g) := by
  induction h with
  | pure soft mem =>
    exact .pure (hg.soft_comp soft) fun v hv => mem _ (by rwa [hg.kwig_comp soft soft] at hv)
  | add _ _ h k => exact .add h k

theorem ortho (h : Shadow P x) (k : Shadow Q y)
    (disj : ∀ v, P v → Q v → False) : kip2 x y = 0 := by
  induction h with
  | add _ _ h k => rw [kip2_add_left, h, k, add_zero]
  | @pure x sx mx =>
    induction k with
    | add _ _ h k => rw [kip2_add_right, h, k, add_zero]
    | @pure y sy my =>
      have h : kip2 (kwig x x) (kwig y y) = 0 := by
        have e : (fun v => kip (kwig x x v) (kwig y y v)) = fun _ => 0 := by
          funext v
          by_cases hx : kwig x x v = 0
          · rw [hx, kip_zero_left]
          have hy : kwig y y v = 0 := by
            by_contra k
            exact disj v (mx v hx) (my v k)
          rw [hy, kip_zero_right]
        rw [kip2, e, integralZ_zero]
      rw [sx.kip2_kwig sx sy sy, smul_eq_zero, ← kip2_conj_symm y x] at h
      simpa [(fourierScale_pos A).ne'] using h

end Shadow
end

/-- Simple tensor, scalar amplitudes. -/
def stitch (f g : WallOsc) (z : Duo) := f z.1 * g z.2

section
variable {f g f' g' : WallOsc}

theorem soft_stitch (hf : SoftZ f) (hg : SoftZ g) : SoftZ (stitch f g) :=
  hf.tensor hg (LinearMap.mul _ _)

theorem soft_pair {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) : SoftZ (pair x y) :=
  SoftZ.pi fun i => SoftZ.pi fun j => soft_stitch (hx.apply i) (hy.apply j)

variable [PhaseTheory]

theorem kwig_stitch (hf : SoftZ f) (hg : SoftZ g) (hf' : SoftZ f') (hg' : SoftZ g')
    (v : PairPS) :
    kwig (stitch f g) (stitch f' g') v = kwig f f' (leg1 v) * kwig g g' (leg2 v) :=
  hf.kwig_tensor hf' hg hg' (· * ·)
    (by intros; rw [kip_kc, kip_kc, kip_kc, map_mul]; exact mul_mul_mul_comm ..) v

theorem Shadow.tensor {P Q : Zond → Prop} (hf : Shadow P f) (hg : Shadow Q g) :
    Shadow (fun v => P (leg1 v) ∧ Q (leg2 v)) (stitch f g) := by
  induction hf with
  | @add a b _ _ h k =>
    rw [show stitch (a+b) g = stitch a g + stitch b g from funext fun _ => add_mul ..]
    exact .add h k
  | @pure f sf mf =>
    induction hg with
    | @add a b _ _ h k =>
      rw [show stitch f (a+b) = stitch f a + stitch f b from funext fun _ => mul_add ..]
      exact .add h k
    | pure sg mg =>
      apply Shadow.pure (soft_stitch sf sg)
      intro v hv
      rw [kwig_stitch sf sg sf sg] at hv
      exact ⟨mf _ (left_ne_zero_of_mul hv), mg _ (right_ne_zero_of_mul hv)⟩

end

def Shade (P : Zond → Prop) (x : Rad) : Prop := ∀ i, Shadow P (fun z => x z i)
def Shade₂ (P : PairPS → Prop) (a : Twin) : Prop := ∀ i j, Shadow P (fun z => a z i j)

section
variable {P Q : Zond → Prop} {x y : Rad}
  {L M : PairPS → Prop} {a b : Twin}

theorem Shade.mono (hx : Shade P x) (sub : ∀ v, P v → Q v) : Shade Q x :=
  fun i => (hx i).mono sub

theorem Shade.add (hx : Shade P x) (hy : Shade P y) : Shade P (x+y) :=
  fun i => .add (hx i) (hy i)

theorem Shade.smul (hx : Shade P x) (c : K) : Shade P (c • x) :=
  fun i => (hx i).real c

theorem Shade.sum {ι : Type} (s : Finset ι) {f : ι → Rad} (h : ∀ i, Shade P (f i)) :
    Shade P (∑ i ∈ s, f i) := by
  intro j
  simpa only [Finset.sum_apply, ← Finset.sum_fn] using Shadow.sum s (fun i => h i j)

theorem Shade₂.add (ha : Shade₂ L a) (hb : Shade₂ L b) : Shade₂ L (a+b) :=
  fun i j => .add (ha i j) (hb i j)

variable [PhaseTheory]

theorem Shade.mirror (hx : Shade P x) : Shade (fun v => P (twFlip v)) (mirror x) :=
  fun i => (hx i.rev).comp kOrth_flip

theorem Shade.tensor (hx : Shade P x) (hy : Shade Q y) :
    Shade₂ (fun v => P (leg1 v) ∧ Q (leg2 v)) (pair x y) :=
  fun i j => (hx i).tensor (hy j)

theorem Shade.pair (hx : Shade P x) (hy : Shade Q y)
    (sub : ∀ v, P (leg1 v) → Q (leg2 v) → L v) : Shade₂ L (pair x y) :=
  fun i j => (hx.tensor hy i j).mono (fun v h => sub v h.1 h.2)

theorem Shade₂.rot (ha : Shade₂ L a) (d : Bool) (θ φ : K) :
    Shade₂ (fun v => L (tilt d θ φ v)) (rot d θ φ a) := by
  have h : Shade₂ (fun v => L (tilt d θ φ v)) (rotBos d θ φ a) :=
    fun i j => (ha i j).comp (pt_orth _ _ _)
  intro i j
  simp only [Mixer.rot, hel]
  split
  · exact .add ((h i j).real (weight θ)) ((h i.rev j.rev).smul (off _ _ _))
  · exact h i j

theorem Shade₂.ortho (ha : Shade₂ L a) (hb : Shade₂ M b)
    (disj : ∀ v, L v → M v → False) : kip2 a b = 0 := by
  rw [kip2_pi]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [kip2_pi]
  exact Finset.sum_eq_zero fun j _ => (ha i j).ortho (hb i j) disj

theorem Shade₂.raw (ha : Shade₂ L a) (hb : Shade₂ M b)
    (disj : ∀ v, L (tilt false θ φ (tilt true τ ψ v)) → M v → False) :
    raw a b θ φ τ ψ = 0 :=
  hb.ortho ((ha.rot _ _ _).rot _ _ _) (fun v h k => disj v k h)

end

/-! ## Phase support of installed legs -/

def piece (p : ℝ) (e : Cap) (x : Rad) : Rad :=
  fun z i => Cap.ket e p (fun w => x w i) z

def closePiece (p : ℝ) (e : Cap) (x : Rad) : Rad :=
  fun z i => Cap.close e p (fun w => x w i) z

section
variable {x : Rad}

theorem sum_piece (hp : 0 < p) (hx : RadBand p x) :
    ∑ e, piece p e x = x := by
  funext z i
  simp only [Finset.sum_apply]
  exact congrFun (Cap.sum_ket (x := fun w => x w i) hp
    (fun z h => hx.annular z (fun k => h (congrFun k i)))) z

variable [ElemTheory]

theorem band_piece (hp : 0 < p) (hx : RadBand p x) (e : Cap) :
    Band (2*p) (piece p e x) :=
  PhaseBand.pi fun i => Cap.band_ket e hp (hx.band.apply i)

theorem band_closePiece (hp : 0 < p) (hx : RadBand p x) (e : Cap) :
    Band (2*p) (closePiece p e x) :=
  PhaseBand.pi fun i => Cap.band_close e hp (hx.band.apply i)

variable [InstallTheory] {q u : K}

theorem sum_pre (hp : 0 < p) (hx : RadBand p x) (q : K) (hu : 0 < u) :
    ∑ e, pre q u (piece p e x) = pre q u x := by
  have h (s : Finset Cap) :
      ∑ e ∈ s, pre q u (piece p e x) = pre q u (∑ e ∈ s, piece p e x) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, (pre_lin q hu).zero]
    | insert _ _ he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he, ih,
        (pre_lin q hu).add (band_piece hp hx _).softZ]
      rw [Finset.sum_fn]
      exact SoftZ.sum fun _ _ => (band_piece hp hx _).softZ
  rw [h, sum_piece hp hx]

variable [PhaseTheory] [RotateTheory] {P : Zond → Prop}

private theorem shade_pre (hx : Band p x) (hu : 0 < u)
    (sub : ∀ Z, Price (-p) Z → ∀ i,
      kwig (fun z => x z i) (fun z => x z i) Z ≠ 0 → P (twChart q u Z)) :
    Shade P (pre q u x) := by
  intro i
  have k := hx.apply i
  refine .pure ((soft_pre hx.softZ q hu).apply i) ?_
  intro X hX
  obtain ⟨Z,rfl⟩ := (kSympl_twChart hu q).bijective.2 X
  have hn := (kwig_winst k.softZ k.softZ q hu Z).symm.trans_ne hX
  exact sub _ ((k.kwig k).support _ hn) _ hn

private theorem shade_annular (hp : 0 < p) (hx : RadBand p x) (hu : 0 < u)
    (sub : ∀ Z, Price (-(2*p)) Z → Low (2*p) Z.1 → P (twChart q u Z)) :
    Shade P (pre q u x) := by
  rw [← sum_pre hp hx q hu]
  exact Shade.sum _ fun e => shade_pre (band_piece hp hx e) hu
    (fun Z h _ k => sub Z h (Cap.low_kwig_ket e k))

end

namespace Scene
variable (S : Scene)

abbrev f := pre S.q S.u
abbrev g := pre S.r S.v

def slow (y : Rad) := double (inst S.r S.v y)

/-- Ket for the folded kernel, with the fast leg not reflected. -/
def front (x y : Rad) := pair (S.f x) (S.slow y)

/-- Corresponding bra, including exchange and reflection. -/
def rear (x y : Rad) :=
  S.front x y +
    pair (mirror (S.f x)) (S.slow y) +
    pair (S.slow y) (S.f x) +
    pair (S.slow y) (mirror (S.f x))

variable {S} {x y : Rad} [ElemTheory] [InstallTheory] [PhaseTheory] [RotateTheory]

private theorem f_full (hx : RadBand S.p x) :
    Shade (fun X => S.Box S.q false X ∧ (S.V ≤ S.U → Low S.large X)) (S.f x) :=
  shade_annular S.hp hx S.hu.pos fun _ h k => ⟨left h, fun u => large_left u k⟩

private theorem f_shade (hx : RadBand S.p x) :
    Shade (S.Box S.q false) (S.f x) :=
  (f_full hx).mono fun _ h => h.1

private theorem m_shade (hx : RadBand S.p x) :
    Shade (S.Box S.q true) (mirror (S.f x)) :=
  (f_shade hx).mirror.mono fun v h => (twFlip_twFlip v) ▸ h.flip

private theorem g_full (hy : RadBand S.p y) :
    Shade (fun Y => S.Box S.r false Y ∧ (S.U ≤ S.V → Low S.large Y)) (S.g y) :=
  shade_annular S.hp hy S.hv.pos fun _ h k => ⟨right h, fun u => large_right u k⟩

private theorem slow_shade (hy : RadBand S.p y) :
    Shade (fun Y => ∃ b, S.Box S.r b Y) (S.slow y) := by
  rw [slow, double_inst]
  have h := g_full hy
  exact ((h.mono fun _ k => ⟨_,k.1⟩).add
    (h.mirror.mono fun v k => ⟨true, (twFlip_twFlip v) ▸ k.1.flip⟩)).smul _

/-- Axis decorrelation on unreflected input (either width order).
The helicity compression needn't satisfy a group law. -/
theorem gram_zero (hx : RadBand S.p x) (hy : RadBand S.p y)
    (low : Low (S.E - 100*S.p) (K.sin ((θ-τ)/2))) (d : Bool) (φ : K) :
    let a := pair (S.f x) (S.g y)
    kip2 (rot d θ φ a) (rot d τ φ a) = 0 := by
  have h := (f_full hx).tensor (g_full hy)
  apply (h.rot d θ φ).ortho (h.rot d τ φ)
  rintro v ⟨⟨hx',_⟩, hy', _⟩ ⟨⟨hx,lx⟩,hy,ly⟩
  have t := turns d (θ-τ) φ (tilt d τ φ v)
  rw [← tilt_add, sub_add_cancel] at t
  exact no_turn t hx hy hx' hy' ((le_total _ _).imp lx ly) low

/-! ## Reduction of the folded kernel

Now order widths U ≥ V.
-/

private theorem rear_shade (hx : RadBand S.p x) (hy : RadBand S.p y) :
    Shade₂ (S.Fits ∘ legs) (S.rear x y) := by
  have f := f_shade hx
  have m := m_shade hx
  have s := slow_shade hy
  refine .add (.add (.add (f.pair s ?_) (m.pair s ?_)) (s.pair f ?_)) (s.pair m ?_)
  · rintro v h ⟨_,k⟩; exact ⟨_,_,.inl ⟨h.tube,k.tube⟩⟩
  · rintro v h ⟨_,k⟩; exact ⟨_,_,.inl ⟨h.tube,k.tube⟩⟩
  · rintro v ⟨_,h⟩ k; exact ⟨_,_,.inr ⟨h.tube,k.tube⟩⟩
  · rintro v ⟨_,h⟩ k; exact ⟨_,_,.inr ⟨h.tube,k.tube⟩⟩

theorem raw_far (fast : S.V ≤ S.U) (hx : RadBand S.p x) (hy : RadBand S.p y)
    (angles : Big S.cut θ ∧ Little S.E τ ∨ Little S.E θ ∧ Big S.cut τ)
    (φ ψ : K) :
    raw (S.front x y) (S.rear x y) θ φ τ ψ = 0 := by
  refine ((f_full hx).tensor (slow_shade hy)).raw (rear_shade hx hy) ?_
  intro v h h'
  rcases angles with ⟨b,l⟩ | ⟨l,b⟩
  · obtain ⟨⟨hx,lx⟩,_,hy⟩ := h
    exact no_far (turns_inv ..) (turns_inv ..) hx hy (lx fast) h' b.neg l.neg
  · have e : tilt false θ φ (tilt true τ ψ v) = tilt true τ ψ (tilt false θ φ v) :=
      Prod.ext (pt_comm ..) (pt_comm ..)
    rw [e] at h
    obtain ⟨⟨hx,lx⟩,_,hy⟩ := h
    exact no_far (turns_inv ..) (turns_inv ..) hx hy (lx fast) h' b.neg l.neg

/-- Near the origin resolve further by caps. -/
private def Cell (S : Scene) (e : Cap) (X : Zond) : Prop :=
  ∃ Z, X = twChart S.q S.u Z ∧
    ∃ x, kwig (Cap.ket e S.p x) (Cap.ket e S.p x) Z ≠ 0

/-- Forbidden bra phase centers. -/
private def Bad (S : Scene) (e : Cap) (W : Zond) : Prop :=
  (∃ i, BroadTube S.r i S.thin W) ∨ BroadTube S.q true S.thin W ∨
  ∀ X, S.Cell e X → Low S.large (X-W)

private theorem f_cell (fast : S.V ≤ S.U) (hx : RadBand S.p x) (e : Cap) :
    Shade (fun X => S.Box S.q false X ∧ Low S.large X ∧ S.Cell e X)
      (S.f (piece S.p e x)) :=
  shade_pre (band_piece S.hp hx e) S.hu.pos fun _ h _ k =>
    ⟨left h, large_left fast (Cap.low_kwig_ket e k), _,rfl,_,k⟩

private theorem f_bad (fast : S.V ≤ S.U) (hx : RadBand S.p x) (e : Cap) :
    Shade (S.Bad e) (S.f x - S.f (closePiece S.p e x)) := by
  have c := band_closePiece S.hp hx e
  have t : S.p ≤ 2*S.p := by aprice [S.hp]
  rw [← (pre_lin _ S.hu.pos).sub hx.band.softZ c.softZ]
  apply shade_pre ((hx.band.mono t t).sub c) S.hu.pos
  intro Z _ _ k
  right; right; rintro _ ⟨_,rfl,_,h⟩
  rw [← (kSympl_twChart S.hu.pos S.q).linear.map_sub]
  exact large_left fast (Cap.low_kwig_sub_far e h k)

private theorem rear_bad (fast : S.V ≤ S.U) (hx : RadBand S.p x) (hy : RadBand S.p y)
    (e : Cap) :
    Shade₂ (S.Bad e ∘ leg1) (S.rear x y - S.front (closePiece S.p e x) y) := by
  have s := slow_shade hy
  have m := m_shade hx
  have sub : S.front x y - S.front (closePiece S.p e x) y =
      pair (S.f x - S.f (closePiece S.p e x)) (S.slow y) := by
    funext z i j
    exact (sub_mul _ _ _).symm
  rw [rear, add_sub_right_comm, add_sub_right_comm, add_sub_right_comm, sub]
  refine .add (.add (.add ((f_bad fast hx e).pair s (fun _ h _ => h))
    (m.pair s (fun _ h _ => .inr (.inl h.tube))))
    (s.pair (f_shade hx) ?_)) (s.pair m ?_) <;>
      rintro v ⟨_,h⟩ _ <;> exact .inl ⟨_,h.tube⟩

private theorem near_piece (fast : S.V ≤ S.U) (hx : RadBand S.p x) (hy : RadBand S.p y)
    (e : Cap) (hθ : Little S.cut θ) (hτ : Little S.cut τ) (φ ψ : K) :
    raw (S.front (piece S.p e x) y) (S.rear x y) θ φ τ ψ =
      raw (S.front (piece S.p e x) y) (S.front (closePiece S.p e x) y) θ φ τ ψ := by
  rw [raw, raw, ← sub_eq_zero, ← kip2_sub_left]
  refine ((f_cell fast hx e).tensor (slow_shade hy)).raw (rear_bad fast hx hy e) ?_
  rintro v ⟨⟨hx,lx,k⟩,_,hy⟩ h
  refine no_near (turns_inv ..) (turns_inv ..) hx hy lx ?_ hθ.neg hτ.neg
  exact Or.imp_right (Or.imp_right (fun l => l _ k)) h

theorem raw_near (fast : S.V ≤ S.U) (hx : RadBand S.p x) (hy : RadBand S.p y)
    (hθ : Little S.cut θ) (hτ : Little S.cut τ) (φ ψ : K) :
    raw (S.front x y) (S.rear x y) θ φ τ ψ =
      ∑ e, raw (S.front (piece S.p e x) y) (S.front (closePiece S.p e x) y) θ φ τ ψ := by
  have a : ∑ e, S.front (piece S.p e x) y = S.front x y := by
    unfold front f
    rw [← sum_pre S.hp hx _ S.hu.pos]
    funext z i j
    simp only [Finset.sum_apply, pair, Finset.sum_mul]
  have lin : IsLinearMap KC (rotBoth θ φ τ ψ) :=
    let l := (hel_linear true τ ψ).mk'.comp (hel_linear false θ φ).mk'
    ⟨fun _ _ => funext fun _ => l.map_add .., fun _ _ => funext fun _ => l.map_smul ..⟩
  rw [← a, raw]
  change kip2 _ (lin.mk' _ _) = _
  rw [map_sum, kip2_sum_right]
  exact Finset.sum_congr rfl fun e _ => near_piece fast hx hy e hθ hτ φ ψ

end Scene

/-! ## Axis tail bound

For strong accuracy we average over a polar angle. Even against
a general soft test (not localized), decorrelation of the input from
its own rotations gives a gain. First, abstractly: average with measure
`ds/s`, pair the average with itself to estimate the cost.
-/

namespace Tail
open Set

variable [IntegrationTheory] [GenericTheory]

/-- dlog estimate about any point of the interval. -/
theorem price_centered {a b s : K} (hs : s ∈ uIcc a b) {f : K → KC}
    (hl : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, Price p ((t-s) • f t)) :
    Price p (∫ᶻ t in a..b, f t) := by
  have one {d} (hd : d ∈ uIcc a b) : Price p (∫ᶻ t in s..d, f t) := by
    have sub : (boxZ s d).set ⊆ uIcc a b := by
      rw [boxZ_set_k]
      exact uIcc_subset_uIcc hs hd
    rw [boxZ_eq_unitZ (hl.mono sub), Cart.content_k, ← integralZ_smul]
    have map : MapsTo (Cart.boxMap s d) (uIcc 0 1) (uIcc a b) := by
      rw [← boxZ_set_k]
      exact fun _ hx => sub (Cart.mapsTo_boxMap s d hx)
    apply price_logMeasure le_rfl zero_le_one
    · exact (LiftsOn.const (d-s)).smul (hl.comp
        ((LiftsOn.const s).add ((LiftsOn.const (d-s)).mul .id)) map)
    · intro x hx
      have e : Cart.boxMap s d x - s = (d-s)*x := add_sub_cancel_left _ _
      rw [smul_smul, mul_comm, ← e]
      exact h _ (map hx)
  have k := boxZ_add_k (hl.mono (union_subset (uIcc_subset_uIcc hs left_mem_uIcc) Subset.rfl))
  rw [eq_sub_of_add_eq' k]
  exact (one right_mem_uIcc).sub (one left_mem_uIcc)

variable [KIPTheory] {T L : K} {h d m n : ℝ}

theorem price_decorrelated (hT : 0 < T) (leT : T ≤ L) (pT : Price h T⁻¹)
    {F : K → Twin} (lF : LiftPacket F (uIcc T L))
    (bF : ∀ s ∈ uIcc T L, Band p (F s)) (pF : ∀ s ∈ uIcc T L, Price m (knorm2 (F s)))
    (gram : ∀ s ∈ uIcc T L, ∀ t ∈ uIcc T L, kip2 (F s) (F t) ≠ 0 → Price (-d) (t-s))
    {b : Twin} (hb : SoftZ b) (pb : Price n (knorm2 b)) :
    Price (m+n+(h-d)/2) (∫ᶻ s in T..L, s⁻¹ • kip2 b (F s)) := by
  have pos : ∀ s ∈ uIcc T L, T ≤ s := by rw [uIcc_of_le leT]; exact fun _ hs => hs.1
  have ne := fun s hs => (hT.trans_le (pos s hs)).ne'

  let g s := s⁻¹ • (F s)
  have lg : LiftPacket g (uIcc T L) :=
    (LiftsOn.id.fst.inv (fun _ h => ne _ h)).smul lF
  have lg' : LiftPacket g (boxZ T L).set := (boxZ_set_k T L).symm ▸ lg
  have bg : ∀ s ∈ (boxZ T L).set, Band p (g s) := by
    rw [boxZ_set_k]
    exact fun s hs => (bF s hs).const_smul s⁻¹

  let a z := ∫ᶻ s in T..L, g s z
  have ha : SoftZ a := (band_integral bg lg').softZ

  let k := -d+(h+(m+m))
  have step : Price k (kip2 a a) := by
    rw [kip_integral ha bg lg']
    apply price_logMeasure hT.le (hT.le.trans leT) (lift_pairing ha lg)
    intro s hs
    rw [kip2_real_right, smul_inv_smul₀ (ne s hs), ← kip2_conj_symm]
    apply Price.conj
    have fs := (bF s hs).softZ
    rw [kip_integral fs bg lg']
    apply price_centered hs (lift_pairing fs lg)
    intro t ht
    rw [kip2_real_right]
    by_cases e : kip2 (F s) (F t) = 0
    · rw [e, smul_zero, smul_zero]; exact Price.zero
    have pt : Price h t⁻¹ :=
      pT.of_le (inv_nonneg.mpr (hT.le.trans (pos t ht))) (inv_anti₀ hT (pos t ht))
    exact (gram s hs t ht e).smul (pt.smul
      (fs.integrableZ.price_kip2 (bF t ht).softZ.integrableZ (pF s hs) (pF t ht)))

  have norm : Price (k/2) (knorm2 a) := by
    rw [knorm2, ← kip2_re]
    exact step.re.sqrt
  rw [show m+n+(h-d)/2 = n + k/2 by unfold k; ring]
  have v := hb.integrableZ.price_kip2 ha.integrableZ pb norm
  rw [kip_integral hb bg lg'] at v
  simpa only [g, kip2_real_right] using v

variable [ElemTheory] [LinChangeTheory] [ArcTheory]

theorem avg_decorrelated (hT : 0 < T) (leT : T ≤ L) (pT : Price h T⁻¹)
    {a b : Twin} (ha : SoftZ a) (pa : Price m (knorm2 a))
    (hb : SoftZ b) (pb : Price n (knorm2 b))
    {θ : K → K} (lθ : Lifts θ) (D : Bool)
    (gram : ∀ s ∈ uIcc T L, ∀ t ∈ uIcc T L, ∀ φ,
      kip2 (rot D (θ s) φ a) (rot D (θ t) φ a) ≠ 0 → Price (-d) (t-s)) :
    Price (m+n+(h-d)/2)
      (∫ᶻ s in T..L, s⁻¹ • kip2 b (avgRot D (θ s) a)) := by
  have hl : LiftsOn (fun z : K × K => z.1⁻¹ • kip2 b (rot D (θ z.1) z.2 a))
      ((boxZ T L).set ×ˢ circleZ.set) := by
    rw [boxZ_set_k, uIcc_of_le leT]
    exact (LiftsOn.id.fst.inv (fun _ h => (hT.trans_le h.1.1).ne')).smul (lift_pairing hb
      ((compressed D).lifts (lift_const ha) (LiftsOn.id.fst.post lθ) LiftsOn.id.snd))
  simp_rw [avg_pairing D ha hb, ← integralZ_smul]
  rw [integralZ_swap_finite hl]
  refine price_circleZ ?_ (fun φ _ => ?_)
  · exact LiftsOn.integralZ_finite
      (hl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => ⟨h.2,h.1⟩))
  · have ⟨p,ba⟩ := ha
    exact price_decorrelated hT leT pT
      ((compressed D).lifts (lift_const ha) (LiftsOn.id.post lθ) (.const φ))
      (fun _ _ => rot_band D ba _ _)
      (fun _ _ => (compressed D).price_norm ha pa _ _)
      (fun _ s _ t => gram _ s _ t φ) hb pb

private theorem price_shell (hT : 0 < T) (leT : T ≤ L) (pT : Price h T⁻¹)
    {a b : Twin} (ha : SoftZ a) (pa : Price m (knorm2 a))
    (hb : SoftZ b) (pb : Price n (knorm2 b))
    {θ : K → K} (lθ : Lifts θ)
    (gram : ∀ D, ∀ s ∈ uIcc T L, ∀ t ∈ uIcc T L, ∀ φ,
      kip2 (rot D (θ s) φ a) (rot D (θ t) φ a) ≠ 0 → Price (-d) (t-s))
    (τ : K) :
    Price (m+n+(h-d)/2) (∫ᶻ s in T..L, s⁻¹ • mixShell a b (θ s) τ) ∧
    Price (m+n+(h-d)/2) (∫ᶻ s in T..L, s⁻¹ • mixShell a b τ (θ s)) := by
  have k (D) := avg_decorrelated hT leT pT ha pa (avg_soft (!D) hb τ)
    (avg_price_norm (!D) hb pb τ) lθ D (gram D)
  simp_rw [shell ha hb]
  constructor
  · simp_rw [avg_comm ha, avg_kip true (avg_soft false ha _) hb]
    exact k false
  · simp_rw [avg_kip false (avg_soft true ha _) hb]
    exact k true

variable [PhaseTheory] [RotateTheory] [InstallTheory]

theorem axis
    {S : Scene} {x y : Rad} (hx : RadBand S.p x) (hy : RadBand S.p y)
    {b : Twin} (hb : SoftZ b)
    (pa : Price m (knorm2 (pair (S.f x) (S.g y)))) (pb : Price n (knorm2 b))
    {η : K} (hη : η = K.sqrt S.u * K.sqrt S.v)
    (hT : 0 < T) (leT : T ≤ 2/η) (pT : Price h T⁻¹) (t : K) :
    let g := bent false η (pair (S.f x) (S.g y)) b
    Price (m+n+(h-100*S.p)/2) (∫ᶻ s in T..2/η, s⁻¹ • g s t) ∧
    Price (m+n+(h-100*S.p)/2) (∫ᶻ s in T..2/η, s⁻¹ • g t s) := by
  have pos : 0 < η :=
    hη.symm ▸ mul_pos (K.sqrt_pos.mpr S.hu.pos) (K.sqrt_pos.mpr S.hv.pos)
  have ex : ExactPrice S.E η := by
    rw [Scene.E, add_div, hη]
    exact (S.hu.exactPrice.sqrt S.hu.pos.le).mul (S.hv.exactPrice.sqrt S.hv.pos.le)
  have bound {s} (hs : s ∈ uIcc T (2/η)) : Price 0 (η*s) := by
    rw [uIcc_of_le leT] at hs
    rw [mul_comm]
    exact (Price.ofNat 2).of_le (mul_pos (hT.trans_le hs.1) pos).le ((le_div_iff₀ pos).mp hs.2)

  have ha := soft_pair (soft_pre hx.band.softZ S.q S.hu.pos) (soft_pre hy.band.softZ S.r S.hv.pos)
  have lift := Bender.lifts_zoom false η
  refine price_shell hT leT pT ha pa hb pb lift ?_ _
  intro D s hs t ht φ hn
  have high : High (S.E - 100*S.p) (K.sin ((bend false (η*s) - bend false (η*t))/2)) := by
    by_contra low
    exact hn (Scene.gram_zero hx hy low _ _)
  have h := (ex.low.inv.mul (Bender.gap (bound hs) (bound ht) high.price)).neg
  rwa [← mul_sub, inv_mul_cancel_left₀ pos.ne', neg_sub, sub_eq_add_neg, neg_add_cancel_left] at h

end Tail
end Weak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
