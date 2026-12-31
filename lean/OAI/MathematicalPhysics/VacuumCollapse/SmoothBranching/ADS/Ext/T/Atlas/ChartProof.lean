module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The tori near the photon sphere

In particular verifies the force asymmetry entering the glide model:
along the two oppositely oriented null vectors the first derivative
of the fiber metric gives two opposite-sign small tilts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas

set_option autoImplicit false

noncomputable section
open scoped KArith

section
open ZoomCalc hiding thin
open scoped Matrix
variable [Request] [Design] [Block]

/-! ## The tilt

First expand in the spatial variable around the central radius, with
quadratic error. Then expand the slope in the photon-width variable,
again with quadratic error. The two steps on different scales are needed
because the tilt term across a glide width is much smaller than
the square of the photon width. -/

def lat (x : KV 2) : K := (mer x 1).cos ^ 2

def sig (x : KV 2) : K := KerrK.sigmaPolar spin (mer x 0) (mer x 1)

def gain (x : KV 2) : K := 2 * mer x 0 / sig x

def pair (a b : K) (x : KV 2) : K :=
  -1 + gain x * ((1 - spin * a * lat x) * (1 - spin * b * lat x)) +
  ((mer x 0) ^ 2 + spin ^ 2) * lat x * a * b

def scale (i j : Hand) : K := if i = j then tick ^ 2 else -tick ^ 2

lemma fiber_eq (i j : Hand) :
    (fun x => fiber x i j) = fun x => scale i j * pair (omega i) (omega j) x := by
  funext x
  rw [fiber, frame_mul, scale]
  congr 1
  simp only [normPair, fiberPolar, Matrix.of_apply, vec2_zero, vec2_one, pair, gain, sig, lat]
  karith

open Ell.Mer

variable {x : KV 2}

lemma lat_sh (h : x ∈ thin) : Shadows (lat x) 1 := by
  simpa using! ((mer_sh h).apply 1).cos.pow 2

lemma sig_sh (h : x ∈ thin) : Shadows (sig x) 9 := by
  rw [show (9:ℝ) = 3 ^ 2 + 0 ^ 2 * Real.sin 0 ^ 2 by simp; norm_num]
  exact (((mer_sh h).apply 0).pow 2).add ((spin_sh.pow 2).mul (((mer_sh h).apply 1).sin.pow 2))

lemma gain_sh (h : x ∈ thin) : Shadows (gain x) (2 * 3 / 9) :=
  ((Shadows.ofNat 2).mul ((mer_sh h).apply 0)).div (sig_sh h) (by norm_num)

lemma factor_price (h : x ∈ thin) : Price 0 (factor x) :=
  ((sig_sh h).div (rad_sh.pow 2) (by norm_num)).price

lemma fiber_price (i j : Hand) (h : x ∈ thin) : Price 0 (fiber x i j) := by
  have oh (k : Hand) : ∃ z, Shadows (omega k) z := by
    fin_cases k
    · exact ⟨_, omega_zero_sh⟩
    · exact ⟨_, omega_one_sh⟩
  obtain ⟨_, hi⟩ := oh i
  obtain ⟨_, hj⟩ := oh j
  have : ∃ z, Shadows (scale i j) z := by
    unfold scale
    split
    · exact ⟨_, tick_sh.pow 2⟩
    · exact ⟨_, (tick_sh.pow 2).neg⟩
  obtain ⟨_, hs⟩ := this
  rw [congrFun (fiber_eq i j) x]
  exact (hs.mul ((Shadows.one.neg.add ((gain_sh h).mul
    ((Shadows.one.sub ((spin_sh.mul hi).mul (lat_sh h))).mul
      (Shadows.one.sub ((spin_sh.mul hj).mul (lat_sh h)))))).add
    ((((((mer_sh h).apply 0).pow 2).add (spin_sh.pow 2)).mul (lat_sh h)).mul hi |>.mul hj))).price

section
variable [ArcTheory] [ElemTheory]

lemma lat_hol : Hol lat thin :=
  fun _ hf hx => (((mer_hol hf hx).apply 1).cos (fun _ ht =>
    ((mer_sh (hx ht)).apply 1).price.sub
      ((mer_sh (hx zero_mem_delta)).apply 1).price)).pow 2

lemma sig_hol : Hol sig thin := by
  refine ((mer_hol.apply 0).pow 2).add ((Hol.const (spin ^ 2)).mul ?_)
  exact fun _ hf hx => (((mer_hol hf hx).apply 1).sin (fun _ ht =>
    ((mer_sh (hx ht)).apply 1).price.sub
      ((mer_sh (hx zero_mem_delta)).apply 1).price)).pow 2

lemma gain_hol : Hol gain thin :=
  ((Hol.const _).mul (mer_hol.apply 0)).div sig_hol
    (fun _ h => (sig_sh h).exactPrice (by norm_num))

lemma factor_hol : Hol factor thin :=
  sig_hol.div (.const (rad ^ 2))
    (fun _ _ => (rad_sh.pow 2).exactPrice (by norm_num))

lemma fiber_hol_apply (i j : Hand) : Hol (fun x => fiber x i j) thin := by
  have h (k : Hand) : Hol (fun x => 1 - spin * omega k * lat x) thin :=
    (Hol.const _).sub ((Hol.const _).mul lat_hol)
  rw [fiber_eq]
  exact (Hol.const _).mul (((Hol.const _).add
    (gain_hol.mul ((h i).mul (h j)))).add
    ((((((mer_hol.apply 0).pow 2).add (.const _)).mul lat_hol).mul (.const _)).mul (.const _)))

lemma fiber_hol : Hol fiber thin := by
  exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr (fiber_hol_apply i)

end

lemma lat_lifts : LiftsOn lat thin :=
  (mer_model.lifts.apply 1).cos.pow 2

lemma sig_lifts : LiftsOn sig thin :=
  ((mer_model.lifts.apply 0).pow 2).add
    ((LiftsOn.const _).mul ((mer_model.lifts.apply 1).sin.pow 2))

lemma gain_lifts : LiftsOn gain thin :=
  ((LiftsOn.const _).mul (mer_model.lifts.apply 0)).div sig_lifts
    (fun _ h => ((sig_sh h).pos (by norm_num)).ne')

lemma factor_lifts : LiftsOn factor thin :=
  sig_lifts.div (.const (rad ^ 2)) (fun _ _ => pow_ne_zero _ rad_pos.ne')

lemma fiber_lifts_apply (i j : Hand) : LiftsOn (fun x => fiber x i j) thin := by
  have h (k : Hand) : LiftsOn (fun x => 1 - spin * omega k * lat x) thin :=
    (LiftsOn.const _).sub ((LiftsOn.const _).mul lat_lifts)
  rw [fiber_eq]
  exact (LiftsOn.const _).mul (((LiftsOn.const _).add
    (gain_lifts.mul ((h i).mul (h j)))).add
    ((((((mer_model.lifts.apply 0).pow 2).add (.const _)).mul lat_lifts).mul
      (.const _)).mul (.const _)))

lemma fiber_lifts : LiftsOn fiber thin := by
  exact LiftsOn.pi_iff.mpr fun i => LiftsOn.pi_iff.mpr (fiber_lifts_apply i)

/-! ### Slope at the origin -/

lemma lat_zero : lat 0 = 1 := by simp [lat, mer_zero]

lemma sig_zero : sig 0 = rad ^ 2 := by simp [sig, KerrK.sigmaPolar, mer_zero]

lemma gain_zero : gain 0 = 2 / rad := by
  rw [gain, sig_zero, mer_zero, vec2_zero, sq, mul_div_mul_right _ _ rad_pos.ne']

def slope (a b : K) : K :=
  -(2 / rad ^ 2) * (1 - spin * a) * (1 - spin * b) +
    2 * rad * a * b

section
variable [ElemTheory] (v : KV 2)

lemma mer0_deriv :
    HasDifZ (fun x => mer x 0) 0 v (scaleR 0 * v 0) := by
  simpa only [merJac, Matrix.mulVec_diagonal, Pi.zero_apply, vec2_zero] using
    (mer_hasDifZ .zero v).apply 0

lemma lat_deriv : HasDifZ lat 0 v 0 :=
  (((mer_hasDifZ .zero v).apply 1).cos.pow 2).congr_value (by simp [mer_zero])

lemma sig_deriv : HasDifZ sig 0 v (2 * rad * (scaleR 0 * v 0)) :=
  (((mer0_deriv v).pow 2).add
    ((HasDifZ.const (spin ^ 2)).mul (((mer_hasDifZ .zero v).apply 1).sin.pow 2))
    ).congr_value (by simp [mer_zero])

lemma gain_deriv : HasDifZ gain 0 v (-(2 / rad ^ 2) * (scaleR 0 * v 0)) := by
  have hr := pow_ne_zero 2 rad_pos.ne'
  refine (((HasDifZ.const _).mul (mer0_deriv v)).div (sig_deriv v)
    (by rw [sig_zero]; exact hr)).congr_value ?_
  rw [sig_zero, mer_zero, vec2_zero]
  apply (div_eq_iff (pow_ne_zero _ hr)).mpr
  karith [div_mul_cancel₀ 2 hr * ((scaleR 0 * v 0) * rad ^ 2)]

lemma factor_deriv : HasDifZ factor 0 v (2 / rad * scaleR 0 * v 0) := by
  have hr := pow_ne_zero 2 rad_pos.ne'
  refine ((sig_deriv v).div (.const _) hr).congr_value ?_
  apply (div_eq_iff (pow_ne_zero _ hr)).mpr
  karith [div_mul_cancel₀ 2 rad_pos.ne' * ((scaleR 0 * v 0) * rad ^ 3)]

lemma pair_deriv (a b : K) : HasDifZ (pair a b) 0 v (slope a b * (scaleR 0 * v 0)) := by
  have h (c : K) : HasDifZ (fun x => 1 - spin * c * lat x) 0 v 0 :=
    ((HasDifZ.const _).sub ((HasDifZ.const _).mul (lat_deriv v))).congr_value (by simp)
  refine (((HasDifZ.const _).add
    ((gain_deriv v).mul ((h a).mul (h b)))).add
    ((((((mer0_deriv v).pow 2).add (.const _)).mul (lat_deriv v)).mul
      (.const _)).mul (.const _))).congr_value ?_
  simp [mer_zero, lat_zero]
  unfold slope
  karith

lemma fiber_deriv (i j : Hand) :
    HasDifZ (fun x => fiber x i j) 0 v
      (scale i j * slope (omega i) (omega j) * scaleR 0 * v 0) := by
  rw [fiber_eq]
  exact ((HasDifZ.const _).mul (pair_deriv v _ _)).congr_value (by karith)
end

/-- For a null direction we can extract a small factor from the slope. -/
def force (a : K) : K :=
  2 / rad ^ 2 * (K.real ridgeR + 3 * K.real (√3) * a -
    (rad + 3) * (K.real (√3) / 2) * spin * a ^ 2)

lemma slope_eq (i : Hand) : slope (omega i) (omega i) = sZ * force (omega i) := by
  let a := omega i
  have h := congrFun (fiber_eq i i) 0
  rw [fiber_zero, scale, ite_eq_left rfl, ite_eq_left rfl] at h
  have hn : pair a a 0 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 tick_pos.ne')
  rw [pair, mer_zero, vec2_zero, gain_zero, lat_zero] at hn
  have hc : rad ^ 3 * a ^ 2 =
      rad - spin ^ 2 * rad * a ^ 2 - 2 * (1 - spin * a) ^ 2 := by
    karith [hn * rad, div_mul_cancel₀ 2 rad_pos.ne' * ((1 - spin * a) ^ 2)]
  calc
    slope a a = 2 / rad ^ 2 * (rad ^ 3 * a ^ 2 - (1 - spin * a) ^ 2) := by
      unfold slope
      karith [div_mul_cancel₀ 2 (pow_ne_zero 2 rad_pos.ne') * (rad * a ^ 2)]
    _ = sZ * force a := by
      rw [hc, force, mul_left_comm sZ]
      congr 1
      unfold spin
      karith [show rad = 3 + sZ * K.real ridgeR from rfl]

/-- Leading constants with error at the photon-width scale. -/
def Mark (a : K) (x : ℝ) : Prop := Price sVal (a - K.real x)

namespace Mark
variable {a b : K} {u v : ℝ}

lemma sh (h : Mark a u) : Shadows a u := by
  have k := (Price.high h sVal_pos).shadows.add (.real u)
  rwa [sub_add_cancel, zero_add] at k

lemma zero_iff : Mark a 0 ↔ Price sVal a := by simp [Mark]

lemma real (u : ℝ) : Mark (K.real u) u := by simp [Mark]

lemma one : Mark 1 1 := by simpa using real 1

lemma ofNat (n : ℕ) [n.AtLeastTwo] : Mark ofNat(n) ofNat(n) := by
  simpa only [map_ofNat] using real ofNat(n)

lemma two : Mark 2 2 := ofNat 2

lemma three : Mark 3 3 := ofNat 3

lemma add (h : Mark a u) (g : Mark b v) : Mark (a + b) (u + v) := by
  rw [Mark, map_add, add_sub_add_comm]
  exact Price.add h g

lemma neg (h : Mark a u) : Mark (-a) (-u) := by
  rw [Mark, map_neg, ← neg_sub' a]
  exact Price.neg h

lemma sub (h : Mark a u) (g : Mark b v) : Mark (a - b) (u - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

lemma mul (h : Mark a u) (g : Mark b v) : Mark (a * b) (u * v) := by
  rw [Mark, map_mul, show a * b - K.real u * K.real v =
    (a - K.real u) * b + (b - K.real v) * K.real u by karith]
  have e := (Price.mul h g.sh.price).add (Price.mul g (.real u))
  rwa [add_zero] at e

lemma sq (h : Mark a u) : Mark (a ^ 2) (u ^ 2) := by rw [pow_two, pow_two]; exact h.mul h

lemma div (h : Mark a u) (g : Mark b v) (hv : v ≠ 0) : Mark (a / b) (u / v) := by
  let c := K.real (u / v)
  have p := h.sub ((real (u / v)).mul g)
  rw [div_mul_cancel₀ _ hv, sub_self, zero_iff] at p
  have r := g.sh.low hv
  change Price sVal (a / b - c)
  rw [div_sub' r.ne_zero, mul_comm b c]
  simpa only [sub_zero] using p.div r

lemma sqrt (h : Mark a u) (hu : 0 < u) : Mark a.sqrt (√u) := by
  have l := (h.sh.sqrt.add (.real (√u))).low
    (add_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hu)).ne'
  have p := Price.div h l
  rwa [sub_zero, show (a - K.real u) / (a.sqrt + K.real (√u)) = a.sqrt - K.real (√u) from
    (div_eq_iff l.ne_zero).mpr (by
      karith [show K.real (√u) ^ 2 = K.real u by rw [← map_pow, Real.sq_sqrt hu.le],
        K.sq_sqrt (h.sh.pos hu).le])] at p

lemma sZ_mark : Mark sZ 0 := zero_iff.mpr (.mon _)

lemma rad_mark : Mark rad 3 := by simpa using! three.add (sZ_mark.mul (real ridgeR))

lemma spin_mark : Mark spin 0 := by
  simpa using! ((real (√3)).mul sZ_mark).div two two_ne_zero

lemma delta_mark : Mark (delta rad) 3 := by
  rw [show (3:ℝ) = 3 ^ 2 - 2 * 3 + 0 ^ 2 by karith]
  exact (rad_mark.sq.sub (two.mul rad_mark)).add spin_mark.sq

lemma axial_mark : Mark axial 9 := by
  rw [show (9:ℝ) = 3^2 + 0^2 + 2/3 * 0^2 by karith]
  exact (rad_mark.sq.add spin_mark.sq).add
    ((two.div rad_mark (by norm_num)).mul spin_mark.sq)

lemma tick_sq_mark : Mark (tick ^ 2) (3/2) := by
  rw [tick, K.sq_sqrt (div_pos (div_pos axial_pos (delta_pos rad_sh)) zero_lt_two).le,
      show (3/2:ℝ) = 9 / 3 / 2 by karith]
  exact (axial_mark.div delta_mark (by norm_num)).div two two_ne_zero

lemma omega_mark (i : Hand) :
    Mark (omega i) ((if i = 0 then 1 else -1) * (√3 / 9)) := by
  have h := (two.div rad_mark (by norm_num)).mul spin_mark
  have g := delta_mark.sqrt (by norm_num)
  unfold omega
  split
  · simpa using (h.add g).div axial_mark (by norm_num)
  · simpa [neg_div] using (h.add g.neg).div axial_mark (by norm_num)

lemma scaleR_mark : Mark (scaleR 0) (√3 / 3) := by
  rw [scaleR, radius_zero]
  exact (delta_mark.sqrt (by norm_num)).div rad_mark (by norm_num)

lemma congr (h : Mark a u) (e : u = v) : Mark a v := e ▸ h

lemma factor_mark : Mark (2 / rad * scaleR 0) (2 * √3 / 9) := by
  rw [show 2 * √3 / 9 = 2 / 3 * (√3 / 3) by karith]
  exact (two.div rad_mark (by norm_num)).mul scaleR_mark

lemma cross_mark :
    Mark (scale 0 1 * slope (omega 0) (omega 1) * scaleR 0) (2 * √3 / 9) := by
  have a := omega_mark 0
  have b := omega_mark 1
  have h : Mark (slope (omega 0) (omega 1)) (-4/9) := by
    have l :=
      ((two.div rad_mark.sq (by norm_num)).neg.mul (one.sub (spin_mark.mul a))).mul
        (one.sub (spin_mark.mul b))
    have r := ((two.mul rad_mark).mul a).mul b
    refine (l.add r).congr ?_
    simp only [ite_true, ite_false, one_ne_zero]
    karith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [show 2 * √3 / 9 = -(3 / 2) * (-4/9) * (√3 / 3) by karith]
  exact (tick_sq_mark.neg.mul h).mul scaleR_mark

lemma tilt_mark (i : Hand) :
    Mark (tick ^ 2 * force (omega i) * scaleR 0) (2 * tilt i) := by
  let z : ℝ := if i = 0 then 1 else -1
  have q : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have a : Mark (omega i) (z * (√3 / 9)) := omega_mark i
  have h : Mark (force (omega i)) (2 / 3 ^ 2 * (ridgeR + z)) := by
    have l := (real ridgeR).add ((three.mul (real (√3))).mul a)
    have r :=
      (((rad_mark.add three).mul
        ((real (√3)).div two two_ne_zero)).mul spin_mark).mul a.sq
    exact (two.div rad_mark.sq (by norm_num)).mul
      ((l.sub r).congr (by karith [q * z]))
  refine ((tick_sq_mark.mul h).mul scaleR_mark).congr ?_
  rw [tilt, ← mul_div_assoc 2 _ (6 * √3)]
  change _ = 2 * (ridgeR + z) / _
  have hp := mul_pos (by norm_num : (0:ℝ) < 6)
    (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
  exact (eq_div_iff hp.ne').mpr (by karith [q * (ridgeR + z)])

end Mark

lemma D_pos : 0 < DVal := by
  unfold DVal
  karith [εVal_pos, twice_εVal_lt_hVal]

lemma D_le : DVal ≤ sVal + sVal := by
  have hs : 2 * s 300 ≤ s 400 := by
    refine le_trans ?_ (s_step (p := 300) (by decide) (by decide) (by decide))
    refine le_trans ?_ ((Slot.step_spec _).tower 2 (by decide)).le
    change 2 * s 300 ≤ 2 ^ (2 ^ s 300)
    exact le_trans (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self)
  have hr : 4 * εVal ≤ hVal := by
    rw [show 4 * εVal = 2 * (s 300 : ℝ) by unfold εVal; karith]
    unfold hVal
    exact_mod_cast hs
  unfold DVal sVal
  karith [hr, εVal_pos]

variable [ArcTheory]

lemma taylor (hx : Price DVal x) {f : KV 2 → K} {a : K} (hf : Hol f thin)
    (hp : ∀ {y}, y ∈ thin → Price 0 (f y))
    (hd : HasDifZ f 0 x a) :
    Price (2 * DVal) (f x - (f 0 + a)) := by
  let v := DZ⁻¹ • x
  have hv : Price 0 v := by
    have g := (ExactPrice.mon DVal).low.inv.smul hx
    rwa [neg_add_cancel] at g
  have e : DZ • v = x := smul_inv_smul₀ (mon_pos _).ne' x
  have sub : disc 0 0 ⊆ thin := fun y hy =>
    High.shadows (by simpa only [mem_disc, sub_zero] using hy)
  have hg := mapsTo_line_disc 0 hv
  have ha := hf (.line 0 v) (hg.mono_right sub)
  have h := ha.price_sub_sum_range (fun _ ht => hp (sub (hg ht)))
    D_pos (Price.mon DVal) 2
  have h0 := (hf.mono sub).at_disc mem_disc_self
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeffZ_zero, coeffZ_one, difZ_line] at h
  change Price _ (f (0 + DZ • v) - (_ + DZ^1 • difZ f 0 v)) at h
  rwa [pow_one, ← h0.difZ_dir_smul, e, hd.difZ, pow_zero, one_smul, zero_smul,
    zero_add, zero_add, zero_add, Nat.cast_ofNat] at h

lemma affine (hx : Price DVal x) {f : KV 2 → K} {a : K} (hf : Hol f thin)
    (hp : ∀ {y}, y ∈ thin → Price 0 (f y)) (h0 : f 0 = 1)
    (hd : HasDifZ f 0 x (a * x 0)) (hm : Mark a (2*√3/9)) :
    Price (2*hVal) (f x - (1 + K.real (2*√3/9)*x 0)) := by
  have h := taylor hx hf hp hd
  have g := Price.mul hm (hx.apply 0)
  rw [show sVal + DVal = 2*hVal by unfold sVal DVal; karith] at g
  rw [h0] at h
  have p : 2*hVal ≤ 2*DVal := by unfold DVal; karith [εVal_pos]
  convert (h.mono p).add g using 1
  karith

variable [ElemTheory]

lemma factor_affine (hx : Price DVal x) :
    Price (2*hVal) (factor x - (1 + K.real (2*√3/9)*x 0)) :=
  affine hx factor_hol factor_price factor_zero (factor_deriv x) Mark.factor_mark

lemma fiber_pair (hx : Price DVal x) :
    Price (2*hVal) (fiber x 0 1 - (1 + K.real (2*√3/9)*x 0)) :=
  affine hx (fiber_hol_apply 0 1) (fiber_price 0 1) (fiber_zero 0 1)
    (fiber_deriv x 0 1) Mark.cross_mark

lemma fiber_tilt (hx : Price DVal x) (i) :
    Price (2*DVal) (fiber x i i - 2*sZ*K.real (tilt i)*x 0) := by
  have h := taylor hx (fiber_hol_apply i i) (fiber_price i i) (fiber_deriv x i i)
  simp only [fiber_zero, scale, ite_true, zero_add, slope_eq] at h
  have p : Price sVal sZ := Price.mon _
  have g := (p.mul (Mark.tilt_mark i)).mul (hx.apply 0)
  rw [map_mul, map_ofNat] at g
  have q : 2 * DVal ≤ sVal + sVal + DVal := by karith [D_le]
  convert h.add (g.mono q) using 1
  karith

end

section

/-! ## Chart domains and coverage -/
open ZoomCalc hiding thin
open scoped Matrix
open AxK Ell.Mer

section
variable [Zoom]

lemma carry {x y : K} {z : ℝ} (h : Shadows x z) (he : High 0 (y - x)) : Shadows y z := by
  have g := he.shadows.add h
  rwa [sub_add_cancel, zero_add] at g

lemma pi_half : Shadows (K.pi / 2) (Real.pi / 2) :=
  (Shadows.real _).div (.ofNat 2) two_ne_zero

lemma slender {x : K} (h : Shadows x 0) : |x| < K.pi / 2 :=
  h.abs.lt pi_half (by rw [abs_zero]; exact Real.pi_div_two_pos)

variable {n : ℕ} {u v : KV n} {z : V n} {a : ℝ}

lemma carryVec (h : Shadows v z) (he : u ∈ disc 0 v) : Shadows u z :=
  Shadows.pi fun i => carry (h.apply i) ((mem_disc.mp he).apply i)

lemma wide (ha : 0 ≤ a) (hu : u ∈ disc a v) : u ∈ disc 0 v := (mem_disc.mp hu).mono ha

lemma bot {p q : KV 4} (h : p ∈ disc a q) : bot2 p ∈ disc a (bot2 q) := by
  rw [mem_disc, high_pi_iff]
  intro i
  fin_cases i
  · exact (mem_disc.mp h).apply 2
  · exact (mem_disc.mp h).apply 3

lemma stack_map {p q : KV 4} (h : p ∈ disc a q) {m : KMat 2 2} (hm : Limited m)
    {x y : KV 2} (he : x ∈ disc a y) :
    stack2 (m *ᵥ top2 p) x ∈ disc a (stack2 (m *ᵥ top2 q) y) := by
  have t : High a (top2 p - top2 q) := by
    rw [high_pi_iff]
    intro i
    fin_cases i
    · exact (mem_disc.mp h).apply 0
    · exact (mem_disc.mp h).apply 1
  obtain ⟨_, lt, t⟩ := t
  have g := hm.price.mulVec t
  rw [zero_add, Matrix.mulVec_sub] at g
  rw [mem_disc, high_pi_iff]
  intro i
  fin_cases i
  · exact (g.high lt).apply 0
  · exact (g.high lt).apply 1
  · exact (mem_disc.mp he).apply 0
  · exact (mem_disc.mp he).apply 1

lemma conserve [ArcTheory] (ha : 0 ≤ a) (hu : u ∈ disc a v) {f : KV n → KV n}
    (hf : Hol f (disc 0 v)) (hp : ∀ y ∈ disc 0 v, Price 0 (f y - f v)) :
    f u ∈ disc a (f v) := by
  have h := (hf.sub (.const (f v))).high_sub_disc hp (wide ha hu) mem_disc_self (mem_disc.mp hu)
  rwa [sub_self, sub_zero, zero_add, sub_zero] at h

end

variable [Request] [Design] [Block] {p q y : KV 4} {x : KV 2} {a : ℝ}

lemma domain_open (hp : p ∈ domain) : disc 0 p ⊆ domain :=
  fun _ h => carryVec hp (bot h)

lemma thin_open (hx : x ∈ thin) : disc 0 x ⊆ thin :=
  fun _ h => carryVec hx h

lemma polarDomain_open (hq : q ∈ polarDomain) : disc 0 q ⊆ polarDomain :=
  fun _ h => carryVec hq (bot h)

lemma r_sh (hq : q ∈ polarDomain) : Shadows (q 2) 3 := Shadows.apply hq 0
lemma y_sh (hq : q ∈ polarDomain) : Shadows (q 3) 0 := Shadows.apply hq 1

lemma polarDomain_subset : polarDomain ⊆ polarDom :=
  fun _ h => ⟨(r_sh h).pos (by norm_num), slender (y_sh h)⟩

section
variable [ArcTheory] [ElemTheory]

lemma mer_map (ha : 0 ≤ a) (hx : x ∈ thin) :
    Set.MapsTo mer (disc a x) (disc a (mer x)) :=
  fun _ h => conserve ha h (mer_hol.mono (thin_open hx)) fun _ k =>
    (mer_sh (thin_open hx k)).price.sub (mer_sh hx).price

lemma unmer_map (ha : 0 ≤ a) (hx : Shadows x (vec2 3 0)) :
    Set.MapsTo unmer (disc a x) (disc a (unmer x)) :=
  fun _ h => conserve ha h (unmer_hol.mono (fun _ k => carryVec hx k)) fun _ k =>
    (unmer_sh (carryVec hx k)).price.sub (unmer_sh hx).price

lemma mer_disc (ha : 0 ≤ a) (hx : x ∈ thin) :
    Set.BijOn mer (disc a x) (disc a (mer x)) := by
  have g := unmer_map ha (mer_sh hx)
  rw [unmer_mer hx] at g
  exact Set.InvOn.bijOn
    ⟨fun _ h => unmer_mer (thin_open hx (wide ha h)),
      fun _ h => mer_unmer (carryVec (mer_sh hx) (wide ha h))⟩ (mer_map ha hx) g

lemma polar_disc (ha : 0 ≤ a) (hp : p ∈ domain) :
    Set.BijOn polar (disc a p) (disc a (polar p)) := by
  have k := polar_maps hp
  refine Set.InvOn.bijOn
    ⟨fun _ h => unpolar_polar (domain_open hp (wide ha h)),
      fun _ h => polar_unpolar (polarDomain_open k (wide ha h))⟩
    (fun _ h => stack_map h frame_limited (mer_map ha hp (bot h))) (fun _ h => ?_)
  rw [← unpolar_polar hp]
  exact stack_map h frame_inv_limited (unmer_map ha k (bot h))
end

section
variable [AxK.Theory]

lemma tube_open (hy : y ∈ tube) : disc 0 y ⊆ tube := by
  intro z hz
  refine ⟨carry hy.1 ?_, carry hy.2 ((mem_disc.mp hz).apply 3)⟩
  obtain ⟨_, lt, k⟩ := mem_disc.mp hz
  exact (price_srad_sub k).high lt

lemma cyl_sh (hy : y ∈ tube) : Shadows (cylrad y) 3 := by
  have e : cylrad y = ((srad y)^2 - (y 3)^2).sqrt :=
    (K.sqrt_eq (cylrad_nonneg y) (by karith [srad_sq' y])).symm
  rw [e, show (3:ℝ) = √(3^2 - 0^2) by simp]
  exact ((hy.1.pow 2).sub (hy.2.pow 2)).sqrt

lemma cyl_pos (hy : y ∈ tube) : 0 < cylrad y := (cyl_sh hy).pos (by norm_num)

lemma polar_mem (hq : q ∈ polarDomain) : AxK.polar q ∈ tube := by
  refine ⟨by rw [srad_polar (polarDomain_subset hq)]; exact r_sh hq, ?_⟩
  simpa using! (r_sh hq).mul (y_sh hq).sin

lemma of_polar_mem (d : q ∈ polarDom) (hy : AxK.polar q ∈ tube) : q ∈ polarDomain := by
  have hr := hy.1
  rw [srad_polar d] at hr
  obtain ⟨u, hu⟩ : Limited (q 3) :=
    pi_half.limited.of_abs_le (d.2.le.trans (le_abs_self _))
  have hab := hu.abs.le pi_half d.2.le
  have e : 3 * Real.sin u = 0 := (hr.mul hu.sin).uniq hy.2
  have k := Real.pi_div_two_pos.le
  have : u = 0 :=
    Real.strictMonoOn_sin.injOn (abs_le.mp hab) ⟨neg_nonpos.mpr k, k⟩ (by
      rw [Real.sin_zero]
      karith [e])
  subst u
  apply Shadows.pi
  intro i
  fin_cases i
  · exact hr
  · exact hu

lemma latpair (hy : y ∈ tube) :
    Shadows (vec2 (srad y) (latitude y)) (vec2 3 0) := by
  obtain ⟨q, d, rfl⟩ := exists_polar (cyl_pos hy)
  rw [srad_polar d, latitude_polar d]
  exact of_polar_mem d hy

lemma project_maps : Set.MapsTo project tube thin :=
  fun _ hy => unmer_sh (latpair hy)

lemma chart_maps : Set.MapsTo chart domain tube :=
  fun _ hp => polar_mem (polar_maps hp)

lemma chart_surj : Set.SurjOn chart domain tube := by
  intro y hy
  obtain ⟨q, d, rfl⟩ := exists_polar (cyl_pos hy)
  have h := of_polar_mem d hy
  exact ⟨_, unpolar_maps h, congrArg AxK.polar (polar_unpolar h)⟩

lemma project_chart (hp : p ∈ domain) : project (chart p) = bot2 p := by
  have d := polarDomain_subset (polar_maps hp)
  rw [project, chart, srad_polar d, latitude_polar d]
  change unmer (bot2 (polar p)) = _
  rw [polar, bot2_stack2, unmer_mer hp]

lemma tube_shiftT (t) : Set.MapsTo (shiftT t) tube tube :=
  fun _ hy => ⟨by rw [srad_shiftT]; exact hy.1, hy.2⟩

lemma tube_rot (z) : Set.MapsTo (rot z) tube tube :=
  fun _ hy => ⟨by rw [srad_rot]; exact hy.1, hy.2⟩

lemma tube_rev : Set.MapsTo rev tube tube :=
  fun _ hy => ⟨by rw [srad_rev]; exact hy.1, by simpa using! hy.2.neg⟩

omit [AxK.Theory] in
lemma centered (hq : q ∈ polarDomain) :
    disc 0 q ⊆ polarPatch (q 1) :=
  fun _ h => ⟨polarDomain_subset (polarDomain_open hq h),
    slender (((mem_disc.mp h).apply 1).shadows)⟩

lemma centered_pos (hq : q ∈ polarDomain) (hy : y ∈ disc 0 (AxK.polar q)) :
    Shadows (rot (-(q 1)) y 1) 3 := by
  refine carry (x := rot (-(q 1)) (AxK.polar q) 1) ?_ ?_
  · rw [← polar_shiftZ, polar_eq]
    simp [AxK.shiftZ]
    simpa using (r_sh hq).mul (y_sh hq).cos
  obtain ⟨_, lt, h⟩ := mem_disc.mp hy
  have g := (price_rot (-(q 1)) h).high lt
  rw [← rotM_mulVec, Matrix.mulVec_sub, rotM_mulVec, rotM_mulVec] at g
  exact g.apply 1

lemma target (hq : q ∈ polarDomain) (hy : y ∈ disc 0 (AxK.polar q)) :
    y ∈ polarTarget (q 1) := (centered_pos hq hy).pos (by norm_num)

lemma polarInv_price (hq : q ∈ polarDomain) (hy : y ∈ disc 0 (AxK.polar q)) :
    Price 0 (polarInv (q 1) y - q) := by
  have patch := polarInv_maps (target hq hy)
  have h : polarInv (q 1) y ∈ polarDomain := latpair (tube_open (polar_mem hq) hy)
  rw [price_pi_iff]
  intro i
  fin_cases i
  · exact ((mem_disc.mp hy).apply 0).price
  · exact (pi_half.limited.of_abs_le (patch.2.le.trans (le_abs_self _))).price
  · exact (r_sh h).price.sub (r_sh hq).price
  · exact (y_sh h).price.sub (y_sh hq).price

public lemma ax_maps [ArcTheory] (ha : 0 ≤ a) (hq : Limited (q 2)) :
    Set.MapsTo AxK.polar (disc a q) (disc a (AxK.polar q)) := by
  intro r h
  refine conserve ha h (hol_polar q) ?_
  intro y hy
  have e := (mem_disc.mp hy).price
  have u : Price 0 (y 2) := by simpa using (e.apply 2).add hq.price
  rw [polar_eq, polar_eq, price_pi_iff]
  intro i
  fin_cases i
  · exact e.apply 0
  all_goals
    simp
    zprice [u,hq.price]

lemma ax_disc [ArcTheory] (ha : 0 ≤ a) (hq : q ∈ polarDomain) :
    Set.BijOn AxK.polar (disc a q) (disc a (AxK.polar q)) := by
  refine Set.InvOn.bijOn
    ⟨fun _ h => polarInv_polar (centered hq (wide ha h)),
      fun _ h => polar_polarInv (target hq (wide ha h))⟩ (fun _ h => ?_) (fun _ h => ?_)
  · exact ax_maps ha (r_sh hq).limited h
  · have hol := hol_polarInv ((centered_pos hq mem_disc_self).low (by norm_num))
    have k := conserve ha h hol
    rw [polarInv_polar (centered hq mem_disc_self)] at k
    exact k fun _ h => polarInv_price hq h

lemma chart_disc [ArcTheory] [ElemTheory] (ha : 0 ≤ a) (hp : p ∈ domain) :
    Set.BijOn chart (disc a p) (disc a (chart p)) :=
  (ax_disc ha (polar_maps hp)).comp (polar_disc ha hp)

lemma project_lifts : LiftsOn project tube := by
  refine unmer_model.lifts.comp ?_ (fun _ h => latpair h)
  apply LiftsOn.pi_iff.mpr
  intro i
  fin_cases i
  · exact model_srad.lifts.mono (Set.subset_univ _)
  · exact model_latitude.lifts.mono (fun _ h => cyl_pos h)

lemma chart_lifts : LiftsOn chart domain :=
  model_polar.lifts.comp polar_lifts (Set.mapsTo_univ _ _)

variable [ArcTheory] [ElemTheory]

lemma chart_hol (hp : p ∈ domain) : Hol chart (disc 0 p) :=
  (hol_polar _).comp (polar_hol.mono (domain_open hp)) (polar_disc le_rfl hp).mapsTo

lemma project_hol (hy : y ∈ tube) : Hol project (disc 0 y) := by
  refine unmer_hol.comp ?_ (fun _ h => latpair (tube_open hy h))
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact hol_srad (hy.1.low (by norm_num))
  · exact hol_latitude ((cyl_sh hy).low (by norm_num))

lemma chart_hasDifZ (hp : p ∈ domain) (v) :
    HasDifZ chart p v (chartJac p *ᵥ v) :=
  ((polar_hasDifZ hp v).comp ((hol_polar _).at_disc mem_disc_self)).congr_value (by
    rw [difZ_polar, Matrix.mulVec_mulVec]
    rfl)

end

lemma metric_chart [KerrK.Theory] (hp : p ∈ domain) :
    (chartJac p)ᵀ * KerrK.bl spin (chart p) * chartJac p = metric p := by
  have h := polar_maps hp
  have e := KerrK.polar_bl (spin_sh.abs.lt .one (by simp)) (polarDomain_subset h)
    ((KerrK.rplus_le _).trans_lt ((Shadows.ofNat 2).lt (r_sh h) (by norm_num)))
  rw [← metric_pull hp, ← e, chartJac, chart, Matrix.transpose_mul]
  simp only [mul_assoc]

lemma scaleR_hol [ArcTheory] [ElemTheory] : Hol scaleR {x | Shadows x 0} :=
  (sqrt_delta_hol.comp radius_hol (fun _ h => radius_sh h)).div
    (.const _) (fun _ _ => rad_sh.exactPrice (by norm_num))

lemma scaleR_lifts : LiftsOn scaleR {x | Shadows x 0} := by
  have r := radius_model.lifts
  exact (((r.pow 2).sub ((LiftsOn.const _).mul r)).add (.const _)).sqrt.div
    (.const _) (fun _ _ => rad_pos.ne')

lemma merJac_det_shadow (hx : x ∈ thin) : ∃ r, Shadows (merJac x).det r ∧ r ≠ 0 := by
  simp only [merJac, Matrix.det_diagonal, Fin.prod_univ_two, vec2_zero, vec2_one]
  exact ⟨_, (scaleR_sh (Shadows.apply hx _)).mul (rad_sh.inv (by norm_num)),
    mul_ne_zero (div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num))
      (inv_ne_zero (by norm_num))⟩

lemma merJac_det_exact (hx : x ∈ thin) : ExactPrice 0 (merJac x).det :=
  let ⟨_,sh,n⟩ := merJac_det_shadow hx
  sh.exactPrice n

lemma diag_det (m n : KMat 2 2) : (diag2 m n).det = m.det * n.det := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  have eq : (diag2 m n).submatrix e e = Matrix.fromBlocks m 0 0 n := by
    ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e, eq, Matrix.det_fromBlocks_zero₁₂]

public lemma polarJac_det_shadow (hp : p ∈ domain) :
    ∃ r, Shadows (polarJac p).det r ∧ r ≠ 0 := by
  rw [polarJac, diag_det, frame_det]
  obtain ⟨_,sh,n⟩ := merJac_det_shadow hp
  refine ⟨_, ((tick_sh.pow 2).mul (omega_zero_sh.sub omega_one_sh)).mul sh, mul_ne_zero ?_ n⟩
  apply mul_ne_zero
  · exact pow_ne_zero _ (Real.sqrt_pos.2 (by norm_num)).ne'
  · karith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]

public lemma chartJac_det_shadow [AxK.Theory] (hp : p ∈ domain) :
    ∃ r, Shadows (chartJac p).det r ∧ r ≠ 0 := by
  rw [chartJac, Matrix.det_mul, det_polarJac]
  have h := polar_maps hp
  obtain ⟨_,sh,n⟩ := polarJac_det_shadow hp
  exact ⟨_, (((r_sh h).pow 2).mul (y_sh h).cos).neg.mul sh, mul_ne_zero (by norm_num) n⟩

lemma chartJac_det_exact [AxK.Theory] (hp : p ∈ domain) : ExactPrice 0 (chartJac p).det :=
  let ⟨_,sh,n⟩ := chartJac_det_shadow hp
  sh.exactPrice n

lemma polar_entry (i j : Fin 4) :
    (fun x => polarJac x i j) = (fun x => scaleR (x 2)) ∨
      ∃ c, Limited c ∧ (fun x => polarJac x i j) = fun _ => c := by
  have h := limited_matrix_iff.mp frame_limited
  fin_cases i <;> fin_cases j
  · exact .inr ⟨_, h 0 0, rfl⟩
  · exact .inr ⟨_, h 0 1, rfl⟩
  · exact .inr ⟨_, .zero, rfl⟩
  · exact .inr ⟨_, .zero, rfl⟩
  · exact .inr ⟨_, h 1 0, rfl⟩
  · exact .inr ⟨_, h 1 1, rfl⟩
  all_goals first
    | exact .inr ⟨_, .zero, rfl⟩
    | exact .inl rfl
    | exact .inr ⟨_, (rad_sh.inv (by norm_num)).limited, rfl⟩

public lemma polarJac_hol [ArcTheory] [ElemTheory] : Hol polarJac domain := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  rcases polar_entry i j with h|⟨_, _, h⟩ <;> rw [h]
  · exact scaleR_hol.comp (Hol.id.apply _) (fun _ h => Shadows.apply h 0)
  exact .const _

lemma polarJac_lifts : LiftsOn polarJac domain := by
  refine LiftsOn.pi_iff.mpr fun i => LiftsOn.pi_iff.mpr fun j => ?_
  change LiftsOn (fun x => polarJac x i j) _
  rcases polar_entry i j with h|⟨_, _, h⟩ <;> rw [h]
  · exact scaleR_lifts.comp (LiftsOn.id.apply _) (fun _ h => Shadows.apply h 0)
  exact .const _

public lemma polarJac_limited (hp : p ∈ domain) : Limited (polarJac p) := by
  refine limited_matrix_iff.mpr fun i j => ?_
  rcases polar_entry i j with h|⟨_, hc, h⟩ <;> rw [congrFun h p]
  · exact (scaleR_sh (Shadows.apply hp 0)).limited
  exact hc

lemma merJac_hol [ArcTheory] [ElemTheory] : Hol merJac thin := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact scaleR_hol.comp (Hol.id.apply _) (fun _ h => Shadows.apply h 0)
  · exact Hol.const 0
  · exact Hol.const 0
  · exact Hol.const rad⁻¹

lemma merJac_lifts : LiftsOn merJac thin := by
  refine LiftsOn.pi_iff.mpr fun i => LiftsOn.pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact scaleR_lifts.comp (LiftsOn.id.apply _) (fun _ h => Shadows.apply h 0)
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact LiftsOn.const rad⁻¹

lemma chartJac_lifts [AxK.Theory] : LiftsOn chartJac domain :=
  (model_polarJac.lifts.comp polar_lifts (Set.mapsTo_univ _ _)).mul polarJac_lifts

lemma chartJac_hol [AxK.Theory] [ArcTheory] [ElemTheory] (hp : p ∈ domain) :
    Hol chartJac (disc 0 p) :=
  ((hol_polarJac _).comp (polar_hol.mono (domain_open hp))
    (polar_disc le_rfl hp).mapsTo).mul (polarJac_hol.mono (domain_open hp))

public lemma axJac_limited (r : Limited (q 2)) : Limited (AxK.polarJac q) := by
  have c : Limited (q 3).cos :=
    Limited.one.of_abs_le ((K.abs_cos_le_one _).trans (le_abs_self _))
  have s : Limited (q 3).sin :=
    Limited.one.of_abs_le ((K.abs_sin_le_one _).trans (le_abs_self _))
  have C : Limited (q 1).cos :=
    Limited.one.of_abs_le ((K.abs_cos_le_one _).trans (le_abs_self _))
  have S : Limited (q 1).sin :=
    Limited.one.of_abs_le ((K.abs_sin_le_one _).trans (le_abs_self _))
  refine limited_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact .one
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .zero
  · exact (r.neg.mul c).mul S
  · exact c.mul C
  · exact (r.neg.mul s).mul C
  · exact .zero
  · exact (r.mul c).mul C
  · exact c.mul S
  · exact (r.neg.mul s).mul S
  · exact .zero
  · exact .zero
  · exact s
  · exact r.mul c

lemma chartJac_limited (hp : p ∈ domain) : Limited (chartJac p) :=
  (axJac_limited (r_sh (polar_maps hp)).limited).mul (polarJac_limited hp)

/-! ## Symmetries -/

lemma top_step (p t z) :
    top2 (p + step t z) = top2 p + frame⁻¹ *ᵥ vec2 t z := ext2 rfl rfl

lemma bot_step (p t z) : bot2 (p + step t z) = bot2 p :=
  ext2 (add_zero _) (add_zero _)

lemma step_dom (t z) (hp : p ∈ domain) : p + step t z ∈ domain := by
  rw [domain, Set.mem_ofPred, bot_step]; exact hp

lemma step_polar (p t z) :
    polar (p + step t z) = AxK.shiftZ z (shiftT t (polar p)) := by
  rw [polar, top_step, bot_step, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ frame_det_unit, Matrix.one_mulVec]
  rfl

lemma chart_step [AxK.Theory] (p t z) :
    chart (p + step t z) = rot z (shiftT t (chart p)) := by
  rw [chart, step_polar, polar_shiftZ, polar_shiftT]; rfl

lemma chart_eq [AxK.Theory] {p p'} (hp : p ∈ domain) (hp' : p' ∈ domain) :
    chart p' = chart p ↔ ∃ k : K, IntK k ∧ p' = p + step 0 (2 * K.pi * k) := by
  rw [eq_comm, chart, chart,
    polar_eq_polar_iff (polarDomain_subset (polar_maps hp)) (polarDomain_subset (polar_maps hp'))]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [mul_comm k, ← shiftT_zero (polar p), ← step_polar]
  refine ⟨fun h => ?_, congrArg _⟩
  rw [← unpolar_polar hp', h, unpolar_polar (step_dom _ _ hp)]

lemma flip_eq (p : KV 4) : flipMat *ᵥ p = polarRev p := by
  funext i
  rw [flipMat, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [polarRev]

lemma top_flip (p : KV 4) : top2 (flipMat *ᵥ p) = -top2 p := by
  rw [flip_eq]
  exact ext2 rfl rfl

lemma bot_flip (p : KV 4) : bot2 (flipMat *ᵥ p) = swap (bot2 p) := by rw [flip_eq]; rfl

lemma flip_dom (hp : p ∈ domain) : flipMat *ᵥ p ∈ domain := by
  rw [domain, Set.mem_ofPred, bot_flip]
  apply Shadows.pi
  intro i
  fin_cases i
  · exact Shadows.apply hp 0
  simpa using! (Shadows.apply hp 1).neg

lemma flip_polar (p) : polar (flipMat *ᵥ p) = flipMat *ᵥ polar p := by
  rw [polar, top_flip, bot_flip, swap, mer_flip, vec2_eta, Matrix.mulVec_neg, flip_eq]
  rfl

lemma chart_flip [AxK.Theory] (p) : chart (flipMat *ᵥ p) = rev (chart p) := by
  rw [chart, flip_polar, flip_eq, polar_polarRev]; rfl

lemma flip_merJac (x : KV 2) (v : KV 2) :
    merJac (swap x) *ᵥ swap v = swap (merJac x *ᵥ v) := by
  apply ext2 <;> simp [merJac, swap, Matrix.mulVec_diagonal]

lemma flip_polarJac (p) : polarJac (flipMat *ᵥ p) * flipMat = flipMat * polarJac p := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, polarJac, polarJac, diag2_mulVec,
    diag2_mulVec, top_flip, bot_flip, bot_flip, flip_merJac, Matrix.mulVec_neg, flip_eq]
  rfl

lemma flip_sq : flipMat * flipMat = (1 : KMat 4 4) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, flip_eq, flip_eq, Matrix.one_mulVec]
  exact ext4 (neg_neg _) (neg_neg _) rfl (neg_neg _)

section
variable [AxK.Theory] [ArcTheory]

lemma polar_deriv (q v : KV 4) :
    HasDifZ AxK.polar q v (AxK.polarJac q *ᵥ v) := by
  rw [← difZ_polar]
  exact ((hol_polar q).at_disc mem_disc_self).hasDifZ _

lemma flip_axJac (q : KV 4) :
    AxK.polarJac (flipMat *ᵥ q) * flipMat = revM * AxK.polarJac q := by
  have h (v : KV 4) : AxK.polarJac (flipMat *ᵥ q) *ᵥ (flipMat *ᵥ v) =
      revM *ᵥ (AxK.polarJac q *ᵥ v) := by
    have g : HasDifZ (fun x => flipMat *ᵥ x) q v (flipMat *ᵥ v) :=
      HasDifZ.id.linear flipMat.toLin'
    have h := g.comp ((hol_polar _).at_disc mem_disc_self)
    rw [difZ_polar, show (fun x => AxK.polar (flipMat *ᵥ x)) =
        (fun x => revM *ᵥ AxK.polar x) by
      funext x; rw [flip_eq, polar_polarRev, revM_mulVec]] at h
    exact h.uniq ((polar_deriv q v).linear revM.toLin')
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]

lemma chartJac_flip (p) : chartJac (flipMat *ᵥ p) = revM * chartJac p * flipMat := by
  calc
    _ = chartJac (flipMat *ᵥ p) * flipMat * flipMat := by rw [mul_assoc, flip_sq, mul_one]
    _ = _ := by rw [chartJac, flip_polar, mul_assoc (AxK.polarJac _), flip_polarJac,
      ← mul_assoc (AxK.polarJac _), flip_axJac, mul_assoc revM, chartJac]

lemma step_axJac (q : KV 4) (t z : K) :
    AxK.polarJac (AxK.shiftZ z (shiftT t q)) = rotM z * AxK.polarJac q := by
  have e : (fun x : KV 4 => AxK.shiftZ z (shiftT t x)) =
      (fun x => x + vec4 t z 0 0) :=
    funext fun _ => ext4 rfl rfl (add_zero _).symm (add_zero _).symm
  have h (v) : AxK.polarJac (AxK.shiftZ z (shiftT t q)) *ᵥ v =
      rotM z *ᵥ (AxK.polarJac q *ᵥ v) := by
    have g : HasDifZ (fun x => AxK.shiftZ z (shiftT t x)) q v v := by
      rw [e]
      exact (HasDifZ.id.add (.const _)).congr_value (add_zero _)
    have h := g.comp ((hol_polar _).at_disc mem_disc_self)
    rw [difZ_polar, show (fun x => AxK.polar (AxK.shiftZ z (shiftT t x))) =
        (fun x => rotM z *ᵥ (AxK.polar x + t • dt)) by
      funext x; rw [polar_shiftZ, polar_shiftT, shiftT_eq_add_smul, rotM_mulVec]] at h
    exact h.uniq ((((polar_deriv q v).add (.const _)).congr_value
      (add_zero _)).linear (rotM z).toLin')
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, h]

lemma chartJac_step (p t z) :
    chartJac (p + step t z) = rotM z * chartJac p := by
  rw [chartJac, chartJac, step_polar, step_axJac, polarJac, polarJac, bot_step, mul_assoc]
end

/-! ## Jacobian as a function in the tube -/

def pose (c s : K) : KMat 4 4 :=
  rows4 (vec4 1 0 0 0) (vec4 0 c (-s) 0) (vec4 0 s c 0) (vec4 0 0 0 1)

def dial (y : KV 4) : KMat 4 4 :=
  pose (y 1 / cylrad y) (y 2 / cylrad y)

lemma jacAt_eq (y) : jacAt y = dial y * Ell.Mer.jac (project y) := rfl

variable [AxK.Theory]

lemma dial_polar (hq : q ∈ polarDomain) :
    dial (AxK.polar q) = rotM (q 1) := by
  have d := polarDomain_subset hq
  rw [dial, cylrad_polar d, polar_eq]
  change pose (_ / _) (_ / _) = pose _ _
  congr 1
  · change q 2 * ((q 3).cos * (q 1).cos) / _ = _
    exact (div_eq_iff (mul_pos d.1 (cos_pos d)).ne').mpr (by karith)
  · change q 2 * ((q 3).cos * (q 1).sin) / _ = _
    exact (div_eq_iff (mul_pos d.1 (cos_pos d)).ne').mpr (by karith)

omit [AxK.Theory] in
public lemma center_step (p) :
    atX (bot2 p) + step (polar p 0) (polar p 1) = p := by
  rw [step, show vec2 (polar p 0) (polar p 1) = frame *ᵥ top2 p from vec2_eta (frame *ᵥ top2 p),
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ frame_det_unit, Matrix.one_mulVec]
  exact ext4 (zero_add _) (zero_add _) (add_zero _) (add_zero _)

lemma jacAt_chart [ArcTheory] (hp : p ∈ domain) : jacAt (chart p) = chartJac p := by
  rw [jacAt_eq, project_chart hp, chart, dial_polar (polar_maps hp), Ell.Mer.jac,
    ← chartJac_step _ (polar p 0), center_step]

lemma proj_step (hy : y ∈ tube) (t z) :
    project (rot z (shiftT t y)) = project y := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [← chart_step, project_chart (step_dom _ _ hp), bot_step, project_chart hp]

lemma jac_step [ArcTheory] (hy : y ∈ tube) (t z) :
    jacAt (rot z (shiftT t y)) = rotM z * jacAt y := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [← chart_step, jacAt_chart (step_dom _ _ hp), chartJac_step, jacAt_chart hp]

lemma project_rev (hy : y ∈ tube) : project (rev y) = swap (project y) := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [← chart_flip, project_chart (flip_dom hp), bot_flip, project_chart hp]

lemma jacAt_rev [ArcTheory] (hy : y ∈ tube) :
    jacAt (rev y) = revM * jacAt y * flipMat := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [← chart_flip, jacAt_chart (flip_dom hp), chartJac_flip, jacAt_chart hp]

omit [AxK.Theory] in
lemma pose_lifts {U : Set (KV 4)} {c s : KV 4 → K}
    (hc : LiftsOn c U) (hs : LiftsOn s U) : LiftsOn (fun x => pose (c x) (s x)) U := by
  refine LiftsOn.pi_iff.mpr fun i => LiftsOn.pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact LiftsOn.const 0 | exact LiftsOn.const 1 | exact hc | exact hs | exact hs.neg

lemma jacAt_lifts : LiftsOn jacAt tube := by
  have j : LiftsOn Ell.Mer.jac thin := by
    have l : LiftsOn atX thin := lifts_stack2 (.const _) .id
    refine chartJac_lifts.comp l (fun x h => ?_)
    rw [domain, Set.mem_ofPred, atX, bot2_stack2]
    exact h
  have k (i) : LiftsOn (fun y => y i / cylrad y) tube :=
    (LiftsOn.id.apply _).div (model_cylrad.lifts.mono (Set.subset_univ _))
      (fun _ h => (cyl_pos h).ne')
  exact (pose_lifts (k _) (k _)).mul (j.comp project_lifts project_maps)

omit [AxK.Theory] in
lemma pose_hol {U : Set (KV 4)} {c s : KV 4 → K}
    (hc : Hol c U) (hs : Hol s U) : Hol (fun x => pose (c x) (s x)) U := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact Hol.const 0 | exact Hol.const 1 | exact hc | exact hs | exact hs.neg

lemma dial_hol [ArcTheory] (hy : y ∈ tube) : Hol dial (disc 0 y) := by
  have k (i) : Hol (fun x => x i / cylrad x) (disc 0 y) :=
    (Hol.id.apply _).div (hol_cylrad ((cyl_sh hy).low (by norm_num)))
      (fun _ h => (cyl_sh (tube_open hy h)).exactPrice (by norm_num))
  exact pose_hol (k _) (k _)

variable [ArcTheory] [ElemTheory]

lemma jacAt_hol (hy : y ∈ tube) : Hol jacAt (disc 0 y) := by
  let f := fun z => atX (project z)
  have h : Hol f (disc 0 y) := hol_stack2 (.const _) (project_hol hy)
  have d : f y ∈ domain := by
    simp only [domain, Set.mem_ofPred, f, atX, bot2_stack2]
    exact project_maps hy
  refine (dial_hol hy).mul ((chartJac_hol d).comp h (h.mapsTo_disc ?_))
  intro z hz
  have k := Shadows.price (project_maps (tube_open hy hz))
  rw [price_pi_iff]
  intro i
  fin_cases i
  · exact .zero
  · exact .zero
  · exact k.apply 0
  · exact k.apply 1

end

open ZoomCalc

public theorem makeGeometry [Request] [Design] [Block]
    [ArcTheory] [ElemTheory] [AxK.Theory] [KerrK.Theory] : Geometry where
  polarDomain_subset := polarDomain_subset
  domain_open := domain_open
  thin_open := thin_open
  tube_open := tube_open
  project_maps := project_maps
  chart_maps := chart_maps
  chart_surj := chart_surj
  chart_lifts := chart_lifts
  chart_hol := chart_hol
  chart_disc ha _ hx := chart_disc ha hx
  chart_hasDifZ := chart_hasDifZ
  chartJac_limited := chartJac_limited
  chartJac_lifts := chartJac_lifts
  chartJac_hol := chartJac_hol
  chartJac_det_exact := chartJac_det_exact
  metric_chart := metric_chart
  chart_eq := chart_eq
  chart_step := chart_step
  chartJac_step := chartJac_step
  chart_flip := chart_flip
  chartJac_flip := chartJac_flip
  project_chart := project_chart
  jacAt_chart := jacAt_chart
  project_lifts := project_lifts
  project_hol := project_hol
  jacAt_lifts := jacAt_lifts
  jacAt_hol := jacAt_hol
  tube_rot := tube_rot
  tube_shiftT := tube_shiftT
  tube_rev := tube_rev
  project_rev := project_rev
  jacAt_rev := jacAt_rev
  scaleR_hol := scaleR_hol
  scaleR_lifts := scaleR_lifts
  merJac_hol := merJac_hol
  merJac_lifts := merJac_lifts
  merJac_det_exact := merJac_det_exact
  mer_disc ha _ hx := mer_disc ha hx
  fiber_hol := fiber_hol
  fiber_lifts := fiber_lifts
  factor_hol := factor_hol
  factor_lifts := factor_lifts
  fiber_tilt := fiber_tilt
  fiber_pair := fiber_pair
  factor_affine := factor_affine
  project_rot hy z := by simpa only [AxK.shiftT_zero] using proj_step hy 0 z
  project_shiftT hy t := by simpa only [AxK.rot_zero] using proj_step hy t 0
  jacAt_rot hy z := by simpa only [AxK.shiftT_zero] using jac_step hy 0 z
  jacAt_shiftT hy t := by simpa only [AxK.rot_zero, AxK.rotM_zero, one_mul] using jac_step hy t 0

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Atlas.makeGeometry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
