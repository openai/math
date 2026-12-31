module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Latitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
import Mathlib.LinearAlgebra.CrossProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Cubature and angular geometry

Reflecting wave proof (ADS `isynth`).

* Cubature on the azimuth and pitch grids, including their use
  to integrate even fields on the sphere. `node_quad`: when variation
  over a mesh cell is cheap, the error is mostly due to omission
  of an equatorial strip of price 5.
* Geometry for the concentration argument. `latitude_error` uses
  cross product decomposition to get joint control: a near collision of
  normals, both almost orthogonal to u, often entails a large
  azimuth derivative of (x · u).
* Some consequences of cubature: we can price discrete concentrations
  with continuous integrals (`Twice.spin_concentrate`, `node_cap`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZMerge ZoomCalc.ZRead KArith
open ZoomCalc
open scoped Matrix

attribute [local zread] Reads.longitude ZMerge.reads_sum

section
variable [Zoom]

theorem price_int [GenericTheory] {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
    {f : A → K} {p : ℝ} (hm : Price 0 μ.mass)
    (hf : LiftsOn f μ.set) (hp : ∀ x ∈ μ.set, Price p (f x)) :
    Price p (integralZ μ f) := by
  simpa only [zero_add, add_zero] using price_integralZ_finite hm hf hp

theorem price_avg [GenericTheory] {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
    {f : A → K} {p : ℝ} (hm : μ.mass = 1)
    (hf : LiftsOn f μ.set) (hp : ∀ x ∈ μ.set, Price p (f x)) :
    Price p (integralZ μ f) :=
  price_int (hm.symm ▸ .one) hf hp

variable [IntegrationTheory]

private def cells (n : K) : MeasureZ K := scaleZ n⁻¹ (gridBoxZ 0 (n-1))

private theorem tile {n : K} (hi : IntK n) (hp : 0 < n) {f : K → K} (hf : Lifts f) :
    integralZ unitZ f = ∫ᶻ k, (∫ᶻ u, f ((k+u)/n) ∂unitZ) ∂cells n := by
  let g (x : K) := n⁻¹ * f (x/n)
  let P := prim 0 g
  have a : Lifts g := by unfold g; zread [hf]; exact hp.ne'
  have b : Pair P g := pair_prim a 0
  have cell (k : K) :
      P (k+1) - P k = n⁻¹ * (∫ᶻ u, f ((k+u)/n) ∂unitZ) := by
    rw [← b.ftc, ← unit_aff a]
    simp only [g, one_mul, integralZ_const_mul]
  have e : P n - P 0 = integralZ unitZ f := by
    rw [← b.ftc]
    have h := box_aff hf n⁻¹ 0 0 n
    simp only [zero_add, mul_zero, inv_mul_cancel₀ hp.ne', ← div_eq_inv_mul] at h
    refine Eq.trans ?_ h
    unfold g
    rw [integralZ_const_mul, div_eq_inv_mul]
  rw [← e, ← gridBoxZ_telescope IntK.zero hi hp.le (b.val.restrict _), cells,
    integral_scaleZ_k, ← integralZ_const_mul]
  exact integralZ_congr fun k _ => cell k

private theorem quad [GenericTheory] {n t : K} {p : ℝ} {f : K → K} (hi : IntK n)
    (hp : 0 < n) (he : Price 256 n⁻¹) (ht : Price 0 t) (hm : (cells n).mass = 1)
    (hf : Lifts f) (ho : ∀ x y, Price 256 (x-y) → Price p (f x - f y)) :
    Price p ((∫ᶻ k, f ((k+t)/n) ∂cells n) - integralZ unitZ f) := by
  have : (cells n).Finite := scaleZ_finite _ _
  rw [tile hi hp hf, ← integralZ_sub]
  refine price_avg hm ?_ fun k _ => ?_
  · zread [hf] <;> exact hp.ne'
  zmerge (unitZ : MeasureZ K) with unitZ_mass
  refine price_avg unitZ_mass ?_ fun u hu => ho _ _ ?_
  · zread [hf]; exact hp.ne'
  rw [← sub_div, add_sub_add_left_eq_sub, div_eq_mul_inv]
  rw [unitZ_set_k] at hu
  zprice +sign [he, ht, hu.1, hu.2]

theorem circle_aff {f : K → K} (hf : Lifts f) :
    integralZ circle f = ∫ᶻ u, f (τ*u) ∂unitZ := by
  have e := unit_aff hf τ 0
  simp only [zero_add] at e
  rw [int_circle, ← e, inv_mul_cancel_left₀ tau_pos.ne']

end

section
variable [Request] [Design] [Block] [IntegrationTheory] [GenericTheory] {p : ℝ} {f : K → K}

theorem spin_quad (hf : Lifts f)
    (ho : ∀ x y, Price 256 (x-y) → Price p (f x - f y)) :
    Price p ((∫ᶻ a, f (spin a) ∂spinZ) - integralZ circle f) := by
  rw [circle_aff hf]
  have g : Lifts (fun u => f (τ*u)) := by zread [hf]
  have h : Price 256 turnPeriod⁻¹ := by zprice [turnPeriod_exact]
  have := quad turnPeriod_int turnPeriod_pos h .zero spinZ_mass g
    (fun x y h => ho _ _ (by rw [← mul_sub]; unfold τ; zprice [h]))
  simp only [add_zero, ← mul_div_assoc] at this
  exact this

private theorem trim (hf : Lifts f) (hp : ∀ x, Price p (f x)) :
    Price (5+p) ((∫ᶻ u, f (mon 5 + (1 - mon 5)*u) ∂unitZ) - integralZ unitZ f) := by
  have g := unit_aff hf (1-mon 5) (mon 5)
  rw [add_sub_cancel] at g
  have e : integralZ (boxZ 0 (mon 5)) f + integralZ (boxZ (mon 5) 1) f =
      integralZ unitZ f := boxZ_add_k (hf.restrict _)
  rw [← e, ← g, sub_mul, one_mul, add_comm (integralZ (boxZ 0 _) f), ← sub_sub,
    sub_sub_cancel]
  exact ((Price.mon 5).mul (price_avg unitZ_mass (by zread [hf]) (fun _ _ => hp _))).sub
    (price_integralZ_finite (by rw [boxZ_mass_k, sub_zero]; exact .mon _) (hf.restrict _)
      (fun _ _ => hp _))

theorem pitch_quad (hf : Lifts f) (hp : ∀ x, Price p (f x))
    (ho : ∀ x y, Price 256 (x-y) → Price (5+p) (f x - f y)) :
    Price (5+p) ((∫ᶻ k, f (pitch k) ∂pitchZ) - integralZ unitZ f) := by
  refine Price.sub_trans ?_ (trim hf hp)
  exact quad pitchCount_int pitchCount_pos (by zprice [pitchCount_exact]) (t := 1/2)
    (by zprice []) pitchZ_mass (f := fun u => f (mon 5 + (1 - mon 5)*u)) (by zread [hf])
    (fun x y h => ho _ _ (by rw [add_sub_add_left_eq_sub, ← mul_sub]; zprice [h]))

end

section
variable [Zoom]

theorem sqrt_diff {a b : K} {p : ℝ} (h : Price p (a-b)) :
    Price (p/2) (a.sqrt - b.sqrt) := by
  have h' : Price p ((a.sqrt + b.sqrt) * (a.sqrt - b.sqrt)) := by
    rw [← sq_sub_sq, K.sq_sqrt', K.sq_sqrt']
    exact h.of_abs_le (abs_max_sub_max_le_abs ..)
  zprice +sign [h', K.sqrt_nonneg a, K.sqrt_nonneg b]

def clip (x : K) := -max (-(max x 0)) (-1)

/-- The mesh sweeps normals on the northern hemisphere.
For convenience clamped when used outside `0 ≤ c ≤ 1`. -/
def face (c α : K) : KS2 := KS2.longitude (α + K.pi) (clip c)

theorem lifts_face : Lifts (fun p : K × K => face p.1 p.2) := by
  unfold face clip; zread

theorem face_eq {c : K} (h : c ∈ Set.Icc 0 1) (α : K) :
    face c α = KS2.longitude (α + K.pi) c := by
  rw [face, clip, max_eq_left h.1, max_eq_left (neg_le_neg h.2), neg_neg]

private theorem clip_abs (x : K) : |clip x| ≤ 1 := by
  rw [clip, abs_neg, abs_le]
  exact ⟨le_max_right .., max_le ((neg_nonpos.mpr (le_max_right ..)).trans zero_le_one)
    (neg_le_self zero_le_one)⟩

private theorem clip_price (x : K) : Price 0 (clip x) :=
  Price.one.of_abs_le ((clip_abs x).trans (le_abs_self _))

theorem price_face {c d a b : K} (hc : Price 256 (c-d)) (ha : Price 256 (a-b)) :
    Price 128 ((face c a).1 - (face d b).1) := by
  have h : Price 256 (clip c - clip d) := by
    refine hc.of_abs_le ?_
    rw [clip, clip, neg_sub_neg, abs_sub_comm]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact abs_max_sub_max_le_abs ..
  have dh : Price (256/2) (K.sqrt (1 - clip c^2) - K.sqrt (1 - clip d^2)) := by
    refine sqrt_diff ?_
    rw [sub_sub_sub_cancel_left, sq_sub_sq]
    zprice [clip_price d, clip_price c, h.sub_symm]
  norm_num at dh
  have aux {x y : K} (hx : Price 0 x) (hxy : |x-y| ≤ |(a+K.pi)-(b+K.pi)|) :
      Price 128 (K.sqrt (1 - clip c^2) * x - K.sqrt (1 - clip d^2) * y) := by
    rw [add_sub_add_right_eq_sub] at hxy
    refine Price.sub_trans (b := K.sqrt (1 - clip d^2) * x) ?_ ?_
    · rw [← sub_mul]; zprice [dh, hx]
    · rw [← mul_sub]; zprice [clip_price d, ha.of_abs_le hxy]
  rw [face, face, KS2.longitude_val _ _ (clip_abs c), KS2.longitude_val _ _ (clip_abs d)]
  intro i; fin_cases i
  · exact aux (.cos _) (K.abs_cos_sub_cos_le ..)
  · exact aux (.sin _) (K.abs_sin_sub_sin_le ..)
  · exact h.mono (by norm_num)

variable [IntegrationTheory]

theorem circle_shift {f : K → K} (hf : Lifts f) (hp : ∀ x, f (x+τ) = f x) (a : K) :
    (∫ᶻ x, f (x+a) ∂circle) = integralZ circle f := by
  rw [int_circle, int_circle, boxZ_translate (hf.restrict _), zero_add]
  have e : integralZ (boxZ τ (τ+a)) f = integralZ (boxZ 0 a) f := by
    have h := boxZ_translate (a := 0) (b := a) (t := τ) (hf.restrict _)
    simp only [hp, zero_add, add_comm a τ] at h
    exact h.symm
  have h₁ := boxZ_add_k (a := 0) (b := τ) (c := τ+a) (hf.restrict _)
  have h₂ := boxZ_add_k (a := 0) (b := a) (c := τ+a) (hf.restrict _)
  rw [← h₁, e, add_comm (integralZ (boxZ 0 τ) _)] at h₂
  rw [add_left_cancel h₂]

theorem hemisphere [GenericTheory] [KBridgeTheory] {H : KS2 → K} (hf : Lifts H)
    (he : ∀ x, H (-x) = H x) :
    integralZ kProb2 H = ∫ᶻ c, (∫ᶻ a, H (face c a) ∂circle) ∂unitZ := by
  let v (z : K) := ∫ᶻ a, H (KS2.longitude a z) ∂circle
  have hv : Lifts v := by unfold v; zread [hf]
  have e (z) : (∫ᶻ a, H (KS2.longitude (a+K.pi) z) ∂circle) = v z := by
    apply circle_shift (f := fun a => H (KS2.longitude a z)) (by zread [hf])
    intro a
    simpa only [one_mul, τ] using congrArg H (KS2.longitude_int a z IntK.one)

  have es (z) : v (-z) = v z := by
    rw [← e (-z)]
    simp only [KS2.longitude_neg, he]
    rfl
  have even := box_flip hv 0 1
  simp only [es, neg_zero] at even
  calc
    _ = 2⁻¹ * integralZ (boxZ (-1) 1) v := sphere_lon hf
    _ = integralZ unitZ v := by
      rw [← boxZ_add_k (b := 0) (hv.restrict _), ← even, ← two_mul,
        inv_mul_cancel_left₀ two_ne_zero]
      rfl
    _ = _ := by
      apply integralZ_congr
      intro c hc
      rw [unitZ_set_k] at hc
      simp only [face_eq hc, e]

end

section
variable [Request] [Design] [Block]

def normal (k a : K) : KS2 := face (pitch k) (spin a)

theorem lifts_normal : Lifts (fun p : K × K => normal p.1 p.2) := by
  unfold normal; zread [lifts_face, lifts_pitch, lifts_spin]

variable [IntegrationTheory] [GenericTheory] [KBridgeTheory]

theorem node_quad {H : KS2 → K} {p : ℝ} (hf : Lifts H) (he : ∀ x, H (-x) = H x)
    (hp : ∀ x, Price p (H x))
    (ho : ∀ x y, Price 128 (x.1 - y.1) → Price (5+p) (H x - H y)) :
    Price (5+p) (nodeAvg (fun k a => H (normal k a)) - integralZ kProb2 H) := by
  let u (c : K) := ∫ᶻ α, H (face c α) ∂circle
  have hu : Lifts u := by unfold u; zread [hf, lifts_face]
  have hp' (c) : Price p (u c) :=
    price_avg circle_mass (by zread [hf, lifts_face]) (fun _ _ => hp _)
  have ho' c d (h : Price 256 (c-d)) : Price (5+p) (u c - u d) := by
    unfold u
    zmerge circle
    exact price_avg circle_mass (by zread [hf, lifts_face])
      (fun _ _ => ho _ _ (price_face h (by rw [sub_self]; exact .zero)))
  rw [hemisphere hf he]
  refine Price.sub_trans ?_ (pitch_quad hu hp' ho')
  unfold nodeAvg
  zmerge pitchZ
  refine price_avg pitchZ_mass (by zread [hf, lifts_pitch, lifts_normal, lifts_face]) ?_
  intro k _
  exact spin_quad (f := fun α => H (face (pitch k) α)) (by zread [hf, lifts_face])
    (fun _ _ h => ho _ _ (price_face (by rw [sub_self]; exact .zero) h))

end

/-! ## Dot product and yaw -/

section

variable [Zoom]

def dp (x y : KS2) := x.1 ⬝ᵥ y.1

def height (x : KS2) := x.1 2

/-- Derivative of dot product as y rotates about the vertical. -/
def drift (x y : KS2) := x.1 1 * y.1 0 - x.1 0 * y.1 1

def accel (x y : KS2) := height x * height y - dp x y

def span (b : K) := K.sqrt (1 - b^2)

theorem dp_comm (x y : KS2) : dp x y = dp y x := dotProduct_comm ..

theorem height_abs (x : KS2) : |height x| ≤ 1 := KSph.abs_le_one x _

theorem dot_nn (x : Fin 3 → K) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_bd (x : Fin 3 → K) (y : KS2) : (x ⬝ᵥ y.1)^2 ≤ x ⬝ᵥ x := by
  have h := dot_nn (x ⨯₃ y.1)
  rw [cross_dot_cross, y.2, mul_one, dotProduct_comm y.1, ← sq] at h
  exact sub_nonneg.mp h

theorem dp_abs (x y : KS2) : |dp x y| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp ((dot_bd x.1 y).trans x.2.le)

theorem span_nn (b : K) : 0 ≤ span b := K.sqrt_nonneg _

theorem span_sq {b : K} (h : |b| ≤ 1) : span b ^ 2 = 1 - b^2 :=
  K.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr h))

theorem span_abs {b : K} (h : |b| ≤ 1) : |span b| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp ((span_sq h).le.trans (sub_le_self _ (sq_nonneg _)))

def north : KS2 := ⟨arr3 0 0 1, by simp [dotProduct, Fin.sum_univ_three]⟩

private theorem dot_north (x : Fin 3 → K) : x ⬝ᵥ north.1 = x 2 := by
  simp [north, dotProduct, Fin.sum_univ_three]

theorem dp_north (x : KS2) : dp x north = height x := dot_north _

private theorem transverse (x y z : KS2) :
    |(x.1 ⨯₃ y.1) ⬝ᵥ z.1| ≤ span (dp x y) := by
  rw [← abs_of_nonneg (span_nn (dp x y)), ← sq_le_sq, span_sq (dp_abs ..)]
  refine (dot_bd _ _).trans ?_
  rw [cross_dot_cross, x.2, y.2, one_mul, dotProduct_comm y.1, ← sq, dp]

private theorem drift_cross (x y : KS2) : drift x y = (y.1 ⨯₃ x.1) 2 := by
  change _ = y.1 0 * x.1 1 - y.1 1 * x.1 0
  rw [mul_comm, mul_comm (y.1 1), drift]

theorem drift_span (x y : KS2) : |drift x y| ≤ span (dp x y) := by
  rw [drift_cross, ← dot_north (y.1 ⨯₃ x.1), dp_comm]
  exact transverse ..

theorem drift_abs (x y : KS2) : |drift x y| ≤ 1 :=
  (drift_span ..).trans (le_of_abs_le (span_abs (dp_abs ..)))

theorem dp_coord (x y : KS2) :
    dp x y = x.1 0 * y.1 0 + x.1 1 * y.1 1 + height x * height y := by
  rw [dp, dotProduct, Fin.sum_univ_three]; rfl

theorem accel_coord (x y : KS2) :
    accel x y = -(x.1 0 * y.1 0 + x.1 1 * y.1 1) := by rw [accel, dp_coord]; karith

theorem span_xy (x : KS2) :
    span (height x)^2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
  rw [span_sq (height_abs x)]
  have h : dp x x = 1 := x.2
  rw [dp_coord] at h
  karith [h]

theorem energy (x y : KS2) :
    drift x y^2 + accel x y^2 = span (height x)^2 * span (height y)^2 := by
  rw [span_xy, span_xy, drift, accel_coord]; karith

theorem accel_abs (x y : KS2) : |accel x y| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  refine (le_add_of_nonneg_left (sq_nonneg (drift x y))).trans ?_
  rw [energy, span_sq (height_abs x)]
  refine (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))).trans ?_
  rw [span_sq (height_abs y)]
  exact sub_le_self _ (sq_nonneg _)

private theorem split_height (x m u : KS2) :
    height m - dp x m * height x =
      ((x.1 ⨯₃ m.1) ⬝ᵥ u.1) * drift x u +
      (dp x u * (dp x u * height m - dp m u * height x) -
        (dp x u * dp x m - dp m u) * height u) := by
  let v := x.1 ⨯₃ m.1
  have h : height m - dp x m * height x = (v ⨯₃ x.1) 2 := by
    unfold v
    rw [cross_cross_eq_smul_sub_smul, x.2, one_smul, dotProduct_comm m.1]
    rfl
  have e : v = (v ⬝ᵥ u.1) • u.1 + (u.1 ⨯₃ (v ⨯₃ u.1)) := by
    rw [cross_cross_eq_smul_sub_smul', u.2, one_smul, add_sub_cancel]
  rw [h, e, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      cross_cross_eq_smul_sub_smul]
  unfold v
  rw [cross_cross_eq_smul_sub_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    x.2, smul_eq_mul, smul_eq_mul, mul_one, dotProduct_comm m.1 x.1, dotProduct_comm u.1 x.1,
    drift_cross]
  rfl

private theorem height_err (x m u : KS2) :
    |height m - dp x m * height x| ≤ span (dp x m) * |drift x u| +
      (2 * (|dp x u| + |dp m u|)) := by
  have e {a b : K} (h : |b| ≤ 1) : |a*b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  rw [split_height x m u, two_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ((abs_sub ..).trans (add_le_add ?_ ?_)))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (transverse ..) (abs_nonneg _)
  · rw [mul_comm]
    exact (e (dp_abs ..)).trans ((abs_sub ..).trans
      (add_le_add (e (height_abs m)) (e (height_abs x))))
  · exact (e (height_abs u)).trans
      ((abs_sub ..).trans (add_le_add (e (dp_abs ..)) le_rfl))

/-- Latitude difference in terms of angular misalignment, the two dot
products with u, and a crucial factor of the azimuth derivative. -/
theorem latitude_error (x m u : KS2) :
    abs (|height x| - |height m|) ≤ span (dp x m)^2 +
      (span (dp x m) * |drift x u| + 2 * (|dp x u| + |dp m u|)) := by
  refine (abs_sub_le _ |dp x m * height x| _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (dp_abs ..)), abs_abs]
    refine (mul_le_of_le_one_right (sub_nonneg.mpr (dp_abs ..)) (height_abs _)).trans ?_
    rw [span_sq (dp_abs ..), ← sq_abs, sub_le_sub_iff_left, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (dp_abs ..)
  · rw [abs_sub_comm]
    exact (abs_abs_sub_abs_le ..).trans (height_err ..)

def yaw (α : K) (y : KS2) := KS2.rotate (KS3.az α) y

theorem yaw_val (a : K) (y : KS2) :
    (yaw a y).1 = arr3 (a.cos*y.1 0 - a.sin*y.1 1)
      (a.sin*y.1 0 + a.cos*y.1 1) (y.1 2) :=
  KS3.az_mulVec ..

theorem yaw_height (a : K) (y : KS2) : height (yaw a y) = height y := by
  unfold height; rw [yaw_val]; rfl

theorem yaw_longitude (a b z : K) :
    yaw a (KS2.longitude b z) = KS2.longitude (a+b) z := by
  apply Subtype.ext
  rw [yaw_val, KS2.longitude_val', KS2.longitude_val',
    K.cos_add, K.sin_add, arr3_0, arr3_1, arr3_2]
  congr 1 <;> karith

theorem yaw_period (y : KS2) : yaw τ y = yaw 0 y := by
  obtain ⟨a, ha⟩ := KS2.exists_longitude y
  rw [← ha, yaw_longitude, yaw_longitude, zero_add, add_comm]
  simpa only [one_mul, τ] using KS2.longitude_int a (y.1 2) IntK.one

attribute [local zread] Reads.ks3_az Reads.ks2_rotate Reads.kdot Reads.ksph_val

theorem lifts_yaw : Lifts (fun p : K × KS2 => yaw p.1 p.2) := by
  unfold yaw; zread

theorem lifts_dp : Lifts (fun p : KS2 × KS2 => dp p.1 p.2) := by
  unfold dp; zread

section
variable [ElemTheory]

private theorem yaw_components (y : KS2) :
    Pair (fun a => (yaw a y).1 0) (fun a => -(yaw a y).1 1) ∧
    Pair (fun a => (yaw a y).1 1) (fun a => (yaw a y).1 0) := by
  have c : Pair K.cos (fun a => -a.sin) :=
    ⟨by zread, by zread, fun _ => (hasDifZ_cos _ _).congr_value (by karith)⟩
  have s : Pair K.sin K.cos :=
    ⟨by zread, by zread, fun _ => (hasDifZ_sin _ _).congr_value (by karith)⟩
  simp only [yaw_val, arr3_0, arr3_1]
  constructor
  · exact ((c.cmul (y.1 0)).sub (s.cmul (y.1 1))).congr (fun _ => by karith) (fun _ => by karith)
  · exact ((s.cmul (y.1 0)).add (c.cmul (y.1 1))).congr (fun _ => by karith) (fun _ => by karith)

private theorem pair_yaw (x y : KS2) :
    Pair (fun a => dp x (yaw a y)) (fun a => drift x (yaw a y)) := by
  obtain ⟨p,q⟩ := yaw_components y
  simp only [dp_coord, yaw_height]
  exact (((p.cmul _).add (q.cmul _)).add (.const _)).congr
    (fun _ => rfl) (fun _ => by unfold drift; karith)

theorem twice_yaw (x y : KS2) :
    Twice (fun a => dp x (yaw a y)) (fun a => drift x (yaw a y))
      (fun a => accel x (yaw a y)) := by
  obtain ⟨p,q⟩ := yaw_components y
  refine ⟨pair_yaw .., ?_, by rw [yaw_period], by rw [yaw_period]⟩
  simp only [drift, accel_coord]
  exact ((p.cmul _).sub (q.cmul _)).congr (fun _ => rfl) (fun _ => by karith)

theorem twice_drift (x y : KS2) :
    Twice (fun a => drift x (yaw a y)) (fun a => accel x (yaw a y))
      (fun a => -drift x (yaw a y)) := by
  have h := twice_yaw x y
  refine ⟨h.next, ?_, h.per', by rw [yaw_period]⟩
  simpa only [accel, yaw_height, zero_sub] using
    (Pair.const (height x * height y)).sub h.pair

end

theorem twice_lon [ElemTheory] (x : KS2) (z : K) :
    Twice (fun a => dp x (KS2.longitude a z))
      (fun a => drift x (KS2.longitude a z)) (fun a => accel x (KS2.longitude a z)) := by
  simpa only [yaw_longitude, add_zero] using twice_yaw x (KS2.longitude 0 z)

theorem twice_lon_drift [ElemTheory] (x : KS2) (z : K) :
    Twice (fun a => drift x (KS2.longitude a z)) (fun a => accel x (KS2.longitude a z))
      (fun a => -drift x (KS2.longitude a z)) := by
  simpa only [yaw_longitude, add_zero] using twice_drift x (KS2.longitude 0 z)

theorem height_lon {z : K} (hz : |z| ≤ 1) (a : K) : height (KS2.longitude a z) = z :=
  KS2.longitude_z _ hz

theorem accel_lon (x : KS2) (a z : K) :
    accel x (KS2.longitude a z) = span z * accel x (KS2.longitude a 0) := by
  simp only [accel_coord, KS2.longitude_val', arr3_0, arr3_1, zero_pow two_ne_zero, sub_zero,
    K.sqrt_one, one_mul, span]
  karith

theorem accel_lon_sub (x : KS2) {z : K} (hz : |z| ≤ 1) (a : K) :
    |accel x (KS2.longitude a z) - accel x (KS2.longitude a 0)| ≤ |z| := by
  rw [accel_lon, abs_sub_comm, ← one_sub_mul, abs_mul]
  have hlo := span_nn z
  have hhi := le_of_abs_le (span_abs hz)
  refine (mul_le_of_le_one_right (abs_nonneg _) (accel_abs ..)).trans ?_
  rw [← sq_le_sq]
  karith [span_sq hz, hhi * hlo]

theorem dp_lon_sub (x : KS2) {z : K} (hz : |z| ≤ 1) (a : K) :
    |dp x (KS2.longitude a z) - dp x (KS2.longitude a 0)| ≤ 2 * |z| := by
  have h := accel_lon_sub x hz a
  have e (y) : dp x y = height x * height y - accel x y := (sub_sub_cancel ..).symm
  rw [e, e (KS2.longitude a 0), height_lon hz, height_lon (by simp),
    sub_sub_sub_comm, mul_zero, sub_zero, two_mul]
  exact (abs_sub ..).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (height_abs x)) h)

/-! ## Concentration in the mesh averages -/

theorem Pair.osc [IntegrationTheory] [GenericTheory] {f g : K → K} (h : Pair f g)
    (hg : ∀ x, Price 0 (g x)) {x y : K} {p : ℝ} (hd : Price p (x-y)) :
    Price p (f x - f y) := by
  rw [← h.ftc]
  simpa only [add_zero] using price_integralZ_finite
    (μ := boxZ y x) (by rw [boxZ_mass_k]; exact hd) (h.dif.restrict _) (fun _ _ => hg _)

theorem E_price (x : K) : Price 0 (E x) := by
  unfold E; zprice +sign []

theorem price_E_sub {x y : K} {p : ℝ} (h : Price p (x-y)) : Price p (E x - E y) := by
  have v (a : K) : 1 + |a| ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne'
  unfold E
  rw [← inv_pow, ← inv_pow, sq_sub_sq, inv_sub_inv (v _) (v _), add_sub_add_left_eq_sub]
  zprice +sign [h.sub_symm.of_abs_le (abs_abs_sub_abs_le y x)]

theorem Twice.concentrate [IntegrationTheory] [GenericTheory] {f g a : K → K}
    (h : Twice f g a) {n B : K} (hn : 0 < n) (ha : ∀ x, |a x| ≤ B) :
    (∫ᶻ x, g x ^ 2 * E (n * f x) ∂circle) ≤ B / n := by
  have b := (h.cmul n).collision (B := n * B) (fun x => by
    rw [abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (ha x) hn.le)
  simp only [mul_pow, mul_assoc, integralZ_const_mul] at b
  rw [le_div_iff₀' hn]
  exact le_of_mul_le_mul_left (by rw [← mul_assoc, ← sq]; exact b) hn

theorem box_concentrate [IntegrationTheory] {n : K} (hn : 0 < n) (t a b : K) :
    (∫ᶻ z in a..b, E (n * (z-t))) ≤ 2 / n := by
  rw [le_div_iff₀' hn]
  simp_rw [mul_sub, sub_eq_neg_add]
  rw [box_aff lifts_E]
  exact box_E ..

end

section
variable [Request] [Design] [Block] [IntegrationTheory] [GenericTheory]

theorem pitch_concentrate {n : K} (hn : 0 < n) (hp : Price (-3) n) (t : K) :
    (∫ᶻ k, E (n * (pitch k - t)) ∂pitchZ) ≤ 3 / n := by
  let f := fun c => E (n * (c - t))
  have ho : ∀ c d, Price 256 (c-d) → Price (5+0) (f c - f d) := by
    intro c d h
    apply price_E_sub
    rw [← mul_sub, sub_sub_sub_cancel_right]
    zprice [hp, h]
  have h := pitch_quad (f := f) (by unfold f; zread [lifts_E]) (fun _ => E_price _) ho
  calc
    _ ≤ 1 / n + integralZ unitZ f := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hn]
      change ((∫ᶻ k, f (pitch k) ∂pitchZ) - _) * _ ≤ _
      zprice +sign [h, hp]
    _ ≤ _ := by
      rw [show (3:K) = 1 + 2 by karith, add_div]
      exact add_le_add le_rfl (box_concentrate hn t 0 1)

theorem Twice.spin_concentrate {f g a : K → K} (h : Twice f g a)
    {n : K} (hn : 0 < n) (hp : Price (-3) n) (ha : ∀ x, |a x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    (∫ᶻ k, g (spin k)^2 * E (n * f (spin k)) ∂spinZ) ≤ 2 / n := by
  have ap (x) : Price 0 (a x) := by zprice +sign [ha x]
  have gp (x) : Price 0 (g x) := by zprice +sign [hg x]
  let F x := g x^2 * E (n * f x)
  have ho : ∀ x y, Price 256 (x-y) → Price 5 (F x - F y) := by
    intro x y hd
    have de : Price 5 (E (n*f x) - E (n*f y)) := by
      apply price_E_sub
      rw [← mul_sub]
      zprice [hp, h.pair.osc gp hd]
    unfold F
    refine Price.sub_trans (b := g y^2 * E (n*f x)) ?_ ?_
    · rw [← sub_mul, sq_sub_sq]
      zprice [h.next.osc ap hd, gp x, gp y, E_price (n*f x)]
    · rw [← mul_sub]; zprice [gp y, de]
  have e := spin_quad (by unfold F; zread [h.pair.val, h.pair.dif, lifts_E]) ho
  change (∫ᶻ k, F (spin k) ∂spinZ) ≤ _
  calc
    _ ≤ 1 / n + integralZ circle F := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hn]
      zprice +sign [e, hp]
    _ ≤ _ := by
      rw [← one_add_one_eq_two, add_div]
      exact add_le_add le_rfl (h.concentrate hn ha)

end

section
variable [Zoom]

theorem dp_neg (x y : KS2) : dp x (-y) = -dp x y :=
  dotProduct_neg ..

theorem price_dp_sub {p : ℝ} (x : KS2) {y z : KS2} (h : Price p (y.1-z.1)) :
    Price p (dp x y - dp x z) := by
  have hx : Price 0 x.1 := KSph.price_zero x
  rw [dp, dp, ← dotProduct_sub]
  simpa only [zero_add] using hx.kdot h

theorem spherical_slice [KS2.Peter] {F : K → K} (hf : LiftsOn F (Set.Icc (-1) 1)) (x : KS2) :
    (∫ᶻ y, F (dp x y) ∂kProb2) = integralZ (boxZ (-1) 1) F / 2 := by
  have P := KS2.Peter.forTarget K
  have e := P.funk (P.deg_zero.mpr ⟨1,rfl⟩) F hf x
  simp only [smul_eq_mul, mul_one] at e
  unfold dp
  rw [e]
  zmerge (boxZ (-1:K) 1)
  intro t ht
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self zero_le_one)] at ht
  rw [KS2.Peter.legendre_zero _ (abs_le.mpr ht), mul_one]

def cap (n b : K) := E (n*(b-1)) + E (n*(b-(-1)))

theorem lifts_cap (n : K) : Lifts (cap n) := by
  unfold cap; zread [lifts_E]

theorem cap_even (n b : K) : cap n (-b) = cap n b := by
  have e : -b - -1 = -(b-1) := by karith
  have e' : -b - 1 = -(b- -1) := by karith
  unfold cap
  rw [e, e', mul_neg, mul_neg, E_neg, E_neg, add_comm]

theorem E_le_cap (n b : K) : E (n*(|b|-1)) ≤ cap n b := by
  have e : cap n |b| = cap n b := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, cap_even]
  rw [← e]
  exact le_add_of_nonneg_right (E_pos _).le

theorem cap_pos (n b : K) : 0 < cap n b := add_pos (E_pos _) (E_pos _)

end

theorem node_cap [Request] [Design] [Block] [IntegrationTheory] [GenericTheory]
    [KS2.Peter] [KBridgeTheory] {n : K} (hn : 0 < n) (hp : Price (-3) n) (x : KS2) :
    nodeAvg (fun k a => cap n (dp x (normal k a))) ≤ 3 / n := by
  let F y := cap n (dp x y)
  have f : Lifts F := by unfold F; zread [lifts_dp, lifts_cap n]
  have e y : F (-y) = F y := by unfold F; rw [dp_neg, cap_even]
  have cost y : Price 0 (F y) := (E_price _).add (E_price _)
  have ho y z (h : Price 128 (y.1-z.1)) : Price (5+0) (F y - F z) := by
    unfold F cap
    rw [add_sub_add_comm]
    refine (price_E_sub ?_).add (price_E_sub ?_) <;>
      rw [← mul_sub, sub_sub_sub_cancel_right] <;>
      zprice [hp, price_dp_sub x h]
  have bd : integralZ kProb2 F ≤ 2 / n := by
    unfold F
    rw [spherical_slice ((lifts_cap n).restrict _), div_le_iff₀ two_pos, mul_two]
    unfold cap
    rw [integralZ_add]
    exact add_le_add (box_concentrate hn ..) (box_concentrate hn ..)
  change nodeAvg (fun k a => F (normal k a)) ≤ _
  calc
    _ ≤ 1 / n + integralZ kProb2 F := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hn]
      zprice +sign [node_quad f e cost ho, hp]
    _ ≤ _ := by
      rw [show (3:K) = 1+2 by karith, add_div]
      exact add_le_add le_rfl bd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge
