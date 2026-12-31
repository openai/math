module

public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Spinor

open scoped FastNormed RealInnerProductSpace Quaternion
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_sub → clm_sub, map_smul → clm_smul
attribute [local simp high] clm_zero clm_add clm_neg clm_sub clm_smul

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

/-!
## Quaternion algebra

We use three inclusions in the quaternions:

* `quat` for spinors (subalgebra),
* `imagQuat` for bivectors (pure imaginary subspace therein),
* `cart` for ordinary vectors (pure imaginary but not necessarily in
  the subalgebra, in the planar case).

We give basic algebra lemmas, in particular that the commutator with
an ordinary vector implements (twice) `spin`.
-/

section

lemma dot_apply (w v : Spinor d) :
    dot w v = ⟪w.1, v.1⟫ + ⟪w.2, v.2⟫ := rfl

lemma dot_comm (w v : Spinor d) : dot w v = dot v w := by
  rw [dot_apply, dot_apply, real_inner_comm, real_inner_comm w.2]

lemma dot_self (w : Spinor d) : dot w w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  simp only [dot_apply, real_inner_self_eq_norm_sq]

lemma dot_self_nonneg (w : Spinor d) : 0 ≤ dot w w := by rw [dot_self]; positivity

@[simp] lemma dot_self_eq_zero {w : Spinor d} : dot w w = 0 ↔ w = 0 := by
  rw [dot_self, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [Prod.ext_iff]

lemma dot_self_pos {w : Spinor d} (hw : w ≠ 0) : 0 < dot w w :=
  lt_of_le_of_ne' (dot_self_nonneg _) (dot_self_eq_zero.not.mpr hw)

lemma ne_zero_left_of_dot {w v : Spinor d} (h : dot w v ≠ 0) : w ≠ 0 :=
  fun e => h (by rw [dot_comm, e, clm_zero])

lemma ne_zero_right_of_dot {w v : Spinor d} (h : dot w v ≠ 0) : v ≠ 0 :=
  fun e => h (by rw [e, clm_zero])

lemma ne_zero_of_unit {w : Spinor d} (h : dot w w = 1) : w ≠ 0 :=
  ne_zero_right_of_dot (h ▸ one_ne_zero)

lemma dot_smul_left (r : ℝ) (w v : Spinor d) : dot (r • w) v = r * dot w v := by
  rw [dot_comm, clm_smul, smul_eq_mul, dot_comm]

lemma dot_smul_self (r : ℝ) (w : Spinor d) : dot (r • w) (r • w) = r ^ 2 * dot w w := by
  rw [dot_smul_left, clm_smul, smul_eq_mul, sq, mul_assoc]

lemma I_nonneg (w : Spinor d) : 0 ≤ w.I := div_nonneg (dot_self_nonneg _) (by norm_num)

lemma I_pos {w : Spinor d} (hw : w ≠ 0) : 0 < w.I :=
  div_pos (dot_self_pos hw) (by norm_num)

@[simp] lemma I_zero : I (0 : Spinor d) = 0 := by rw [I, clm_zero, zero_div]

lemma I_smul (r : ℝ) (w : Spinor d) : I (r • w) = r ^ 2 * I w := by
  rw [I, I, dot_smul_self, mul_div_assoc]

@[simp] lemma I_neg (w : Spinor d) : I (-w) = I w := by simp [I]

/-! ### Quaternions and multiplication -/

lemma quat_apply (w : Spinor d) :
    quat w = ⟨⟪axis _ 0, w.1⟫, ⟪axis _ 1, w.1⟫,
      ⟪axis _ 1, w.2⟫, ⟪-axis _ 0, w.2⟫⟩ := rfl

lemma ofQuat_apply (d) (x : ℍ) :
    ofQuat d x = (x.re • axis _ 0 + x.imI • axis _ 1, x.imJ • axis _ 1 + x.imK • (-axis _ 0)) :=
  rfl

lemma dot_ofQuat (x : ℍ) (w : Spinor d) : dot (ofQuat d x) w = ⟪x, quat w⟫ := by
  simp [Quaternion.inner_def, quat_apply, dot_apply, ofQuat_apply,
    inner_add_left, real_inner_smul_left]
  ring

lemma ofQuat_quat (hd : d = 2 ∨ d = 3) (w : Spinor d) : ofQuat d (quat w) = w := by
  have h (x : V (d - 1)) :
      ⟪axis _ 0, x⟫ • axis _ 0 + ⟪axis _ 1, x⟫ • axis _ 1 = x := by
    rcases hd with rfl | rfl
    · rw [axis_of_ge (show 2 - 1 ≤ 1 from le_rfl), smul_zero, add_zero]
      simpa using! sum_axis_inner x
    · simpa only [Fin.sum_univ_two] using! @sum_axis_inner 2 x
  rw [ofQuat_apply, quat_apply]
  refine Prod.ext (h _) ?_
  simp only [inner_neg_left, neg_smul_neg]
  rw [add_comm, h]

lemma quat_injective (hd : d = 2 ∨ d = 3) : Function.Injective (@quat d) :=
  Function.LeftInverse.injective (ofQuat_quat hd)

lemma inner_quat (hd : d = 2 ∨ d = 3) (w v : Spinor d) :
    ⟪quat w, quat v⟫ = dot w v := by rw [← dot_ofQuat, ofQuat_quat hd]

lemma normSq_quat (hd : d = 2 ∨ d = 3) (w : Spinor d) :
    Quaternion.normSq (quat w) = dot w w :=
  (Quaternion.inner_self _).symm.trans (inner_quat hd ..)

lemma quat_ne_zero (hd : d = 2 ∨ d = 3) {w : Spinor d} (hw : w ≠ 0) : quat w ≠ 0 :=
  (map_ne_zero_iff quat (quat_injective hd)).mpr hw

lemma imI_quat_two (w : Spinor 2) : (quat w).imI = 0 := by
  simp [quat_apply, axis_of_ge (show 2 - 1 ≤ 1 from le_rfl)]

lemma imJ_quat_two (w : Spinor 2) : (quat w).imJ = 0 := by
  simp [quat_apply, axis_of_ge (show 2 - 1 ≤ 1 from le_rfl)]

lemma quat_ofQuat (hd : d = 2 ∨ d = 3) {x : ℍ} (hx : d = 2 → x.imI = 0 ∧ x.imJ = 0) :
    quat (ofQuat d x) = x := by
  simp [quat_apply, ofQuat_apply, inner_add_right, real_inner_smul_right]
  rcases hd with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := hx rfl
    ext <;> simp [h₁, h₂]
  · simp

lemma mul_apply (w v : Spinor d) : mul w v = ofQuat d (quat w * quat v) := rfl

lemma mul_smul_left (r : ℝ) (w v : Spinor d) :
    mul (r • w) v = r • mul w v := by simp

lemma quat_mul (hd : d = 2 ∨ d = 3) (w v : Spinor d) :
    quat (mul w v) = quat w * quat v := by
  rw [mul_apply]
  apply quat_ofQuat hd
  rintro rfl
  simp [imI_quat_two, imJ_quat_two]

lemma quat_one (hd : d = 2 ∨ d = 3) : quat (one d) = 1 :=
  quat_ofQuat hd (fun _ => ⟨rfl, rfl⟩)

include hd

protected lemma mul_assoc (u v w : Spinor d) : mul (mul u v) w = mul u (mul v w) := by
  apply quat_injective hd
  simp only [quat_mul hd, mul_assoc]

protected lemma one_mul (w : Spinor d) : mul (one d) w = w := by
  apply quat_injective hd
  rw [quat_mul hd, quat_one hd, one_mul]

protected lemma mul_one (w : Spinor d) : mul w (one d) = w := by
  apply quat_injective hd
  rw [quat_mul hd, quat_one hd, mul_one]

lemma dot_one : dot (one d) (one d) = 1 := by
  rw [← normSq_quat hd, quat_one hd, map_one]

lemma dot_mul_self (w v : Spinor d) :
    dot (mul w v) (mul w v) = dot w w * dot v v := by
  simp only [← normSq_quat hd, quat_mul hd, map_mul]

lemma I_mul (w v : Spinor d) : I (mul w v) = dot w w * I v := by
  rw [I, I, dot_mul_self hd, mul_div_assoc]

lemma mul_ne {w v : Spinor d} (hw : w ≠ 0) (hv : v ≠ 0) : mul w v ≠ 0 := by
  apply dot_self_eq_zero.not.mp
  rw [dot_mul_self hd]
  exact mul_ne_zero (dot_self_pos hw).ne' (dot_self_pos hv).ne'

omit hd

/-! ### Real part and conjugation -/

/-- Real part. -/
@[expose] def re : Spinor d →L[ℝ] ℝ := dot (one d)

lemma re_quat (w : Spinor d) : (quat w).re = re w := by
  rw [re, one, dot_ofQuat, Quaternion.inner_def, _root_.one_mul]
  simp

/-- Quaternion conjugation. -/
@[expose] def bar : Spinor d →L[ℝ] Spinor d :=
  ((2 : ℝ) • re).smulRight (one d) - 1

lemma bar_apply (w : Spinor d) : bar w = (2 * re w) • one d - w := rfl

include hd

lemma quat_bar (w : Spinor d) : quat (bar w) = star (quat w) := by
  rw [bar_apply, clm_sub, clm_smul, quat_one hd, Quaternion.star_eq_two_re_sub, re_quat,
    ← Quaternion.coe_mul_eq_smul, _root_.mul_one]

lemma bar_bar (w : Spinor d) : bar (bar w) = w := by
  apply quat_injective hd
  rw [quat_bar hd, quat_bar hd, star_star]

lemma bar_mul (w v : Spinor d) : bar (mul w v) = mul (bar v) (bar w) := by
  apply quat_injective hd
  simp only [quat_bar hd, quat_mul hd, star_mul]

lemma dot_bar_self (w : Spinor d) : dot (bar w) (bar w) = dot w w := by
  rw [← normSq_quat hd, quat_bar hd, Quaternion.normSq_star, normSq_quat hd]

lemma bar_ne {w : Spinor d} (hw : w ≠ 0) : bar w ≠ 0 :=
  fun h => hw (by rw [← bar_bar hd w, h, clm_zero])

lemma bar_mul_self (w : Spinor d) : mul (bar w) w = dot w w • one d := by
  apply quat_injective hd
  rw [quat_mul hd, quat_bar hd, Quaternion.star_mul_self, normSq_quat hd,
    clm_smul, quat_one hd, ← Quaternion.coe_mul_eq_smul, _root_.mul_one]

lemma mul_bar_self (w : Spinor d) : mul w (bar w) = dot w w • one d := by
  have h := bar_mul_self hd (bar w)
  rwa [bar_bar hd, dot_bar_self hd] at h

lemma re_mul_comm (w v : Spinor d) : re (mul w v) = re (mul v w) := by
  rw [← re_quat, ← re_quat (mul v w), quat_mul hd, quat_mul hd,
    Quaternion.re_mul, Quaternion.re_mul]
  ring

lemma re_mul_bar (w v : Spinor d) : re (mul w (bar v)) = dot w v := by
  rw [← re_quat, quat_mul hd, quat_bar hd, ← Quaternion.inner_def, inner_quat hd]

lemma re_bar_mul (w v : Spinor d) : re (mul (bar w) v) = dot w v := by
  rw [re_mul_comm hd, re_mul_bar hd, dot_comm]

lemma dot_mul_left (u v w : Spinor d) : dot (mul u v) w = dot v (mul (bar u) w) := by
  simp only [← re_bar_mul hd, bar_mul hd, Spinor.mul_assoc hd]

lemma dot_mul_right (u v w : Spinor d) : dot (mul u v) w = dot u (mul w (bar v)) := by
  simp only [← re_mul_bar hd, bar_mul hd, bar_bar hd, Spinor.mul_assoc hd]

lemma dot_mul_mul_left (u v w : Spinor d) :
    dot (mul u v) (mul u w) = dot u u * dot v w := by
  rw [dot_mul_left hd, ← Spinor.mul_assoc hd, bar_mul_self hd, mul_smul_left,
    Spinor.one_mul hd, clm_smul, smul_eq_mul]

lemma dot_mul_mul_right (u v w : Spinor d) :
    dot (mul u w) (mul v w) = dot w w * dot u v := by
  rw [dot_mul_right hd, Spinor.mul_assoc hd, mul_bar_self hd, clm_smul,
    Spinor.mul_one hd, clm_smul, smul_eq_mul]

omit hd

/-! ### Pure imaginary elements -/

lemma cart_apply (x : V d) :
    cart x = ⟨0, ⟪axis _ 0, x⟫, ⟪axis _ 1, x⟫, ⟪axis _ 2, x⟫⟩ := rfl

lemma ofCart_apply (d) (x : ℍ) :
    ofCart d x = x.imI • axis _ 0 + x.imJ • axis _ 1 + x.imK • axis _ 2 := rfl

lemma inner_cart (x : V d) (q : ℍ) : ⟪cart x, q⟫ = ⟪x, ofCart d q⟫ := by
  rw [real_inner_comm _ x]
  simp [Quaternion.inner_def, cart_apply, ofCart_apply, inner_add_left, real_inner_smul_left]
  ring

lemma imagQuat_two (a : Biv 2) : imagQuat a = ⟨0, 0, 0, a 0⟩ := by
  change a 0 • (⟨0, 0, 0, 1⟩ : ℍ) = _
  ext <;> simp

lemma imagQuat_three (a : Biv 3) : imagQuat a = @cart 3 a := rfl

/-- Imaginary part in angular coordinates. -/
@[expose] def im : Spinor d →L[ℝ] Biv d :=
  (ContinuousLinearMap.adjoint imagQuat).comp quat

lemma dot_imag (a : Biv d) (w : Spinor d) : dot (imag a) w = ⟪a, im w⟫ := by
  change dot (ofQuat d (imagQuat a)) w = _
  rw [dot_ofQuat, im, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

lemma cart_two (x : V 2) : cart x = ⟨0, x 0, x 1, 0⟩ := by
  rw [cart_apply, inner_axis_left (by decide), inner_axis_left (by decide),
    axis_of_ge le_rfl, inner_zero_left]
  rfl

lemma cart_three (x : V 3) : cart x = ⟨0, x 0, x 1, x 2⟩ := by
  rw [cart_apply, inner_axis_left (by decide), inner_axis_left (by decide),
    inner_axis_left (by decide)]
  rfl

include hd

lemma ofCart_cart (x : V d) : ofCart d (cart x) = x := by
  rw [ofCart_apply, cart_apply]
  rcases hd with rfl | rfl
  · simpa [axis_of_ge (le_refl 2), Fin.sum_univ_two] using! sum_axis_inner x
  · simpa only [Fin.sum_univ_three] using! sum_axis_inner x

lemma cart_injective : Function.Injective (@cart d) :=
  Function.LeftInverse.injective (ofCart_cart hd)

lemma quat_imag (a : Biv d) : quat (imag a) = imagQuat a := by
  refine quat_ofQuat hd ?_
  rintro rfl
  simp [imagQuat_two]

lemma re_one : re (one d) = 1 := dot_one hd

lemma re_imag (a : Biv d) : re (imag a) = 0 := by
  rw [← re_quat, quat_imag hd]
  rcases hd with rfl | rfl
  · rw [imagQuat_two]
  · rfl

lemma im_one : im (one d) = 0 := by
  apply ext_inner_left ℝ
  intro a
  rw [← dot_imag, dot_comm, inner_zero_right]
  exact re_imag hd a

lemma dot_imag_imag (a b : Biv d) : dot (imag a) (imag b) = ⟪a, b⟫ := by
  rw [← inner_quat hd, quat_imag hd, quat_imag hd]
  rcases hd with rfl | rfl
  · simp [Quaternion.inner_def, imagQuat_two, inner_biv_two]
  · rw [imagQuat_three, imagQuat_three, inner_cart, ofCart_cart (.inr rfl)]

lemma im_imag (a : Biv d) : im (imag a) = a := by
  apply ext_inner_left ℝ
  intro b
  rw [← dot_imag, dot_imag_imag hd]

lemma decomp (w : Spinor d) : re w • one d + imag (im w) = w := by
  suffices h : ∃ a : Biv d, (quat w).re • (1 : ℍ) + imagQuat a = quat w by
    obtain ⟨a, ha⟩ := h
    have hh : re w • one d + imag a = w := by
      apply quat_injective hd
      rw [clm_add, clm_smul, quat_one hd, quat_imag hd, ← re_quat, ha]
    have : im w = a := by rw [← hh, clm_add, im_imag hd, clm_smul, im_one hd, smul_zero, zero_add]
    rwa [this]
  rcases hd with rfl | rfl
  · refine ⟨(quat w).imK • north 2, ?_⟩
    ext <;> simp [imagQuat_two, imI_quat_two, imJ_quat_two]
  · refine ⟨ofCart 3 (quat w), ?_⟩
    rw [imagQuat_three, cart_three, ofCart_apply]
    ext <;> simp

lemma dot_decomp (w v : Spinor d) :
    dot w v = re w * re v + ⟪im w, im v⟫ := by
  conv_lhs => rw [← decomp hd w]
  rw [clm_add, add_apply, dot_smul_left, dot_imag]
  rfl

lemma dot_self_decomp (w : Spinor d) :
    dot w w = (re w) ^ 2 + ‖im w‖ ^ 2 := by
  rw [dot_decomp hd, real_inner_self_eq_norm_sq, sq (re w)]

lemma bar_imag (a : Biv d) : bar (imag a) = -imag a := by simp [bar_apply, re_imag hd]

lemma imag_mul_self (a : Biv d) :
    mul (imag a) (imag a) = -(‖a‖ ^ 2) • one d := by
  rw [neg_smul, ← real_inner_self_eq_norm_sq, ← dot_imag_imag hd,
    ← mul_bar_self hd, bar_imag hd, clm_neg, neg_neg]

lemma imagQuat_cart_comm (a : Biv d) (x : V d) :
    imagQuat a * cart x - cart x * imagQuat a = (2 : ℝ) • cart (spin a x) := by
  rcases hd with rfl | rfl
  · rw [imagQuat_two, cart_two, spin_two, smul_apply, clm_smul, cart_two,
      perp_zero, perp_one]
    ext <;> simp <;> ring
  · rw [imagQuat_three, cart_three, cart_three, spin_three, cart_three, wedge_three_zero,
      wedge_three_one, wedge_three_two]
    ext <;> simp <;> ring

lemma quat_cart_comm (w : Spinor d) (x : V d) :
    quat w * cart x - cart x * quat w = (2 : ℝ) • cart (spin (im w) x) := by
  conv_lhs => rw [← decomp hd w]
  rw [clm_add, clm_smul, quat_one hd, quat_imag hd, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, _root_.one_mul, _root_.mul_one, add_sub_add_left_eq_sub,
    imagQuat_cart_comm hd]

lemma imagQuat_north : imagQuat (north d) = ⟨0, 0, 0, 1⟩ := by
  rcases hd with rfl | rfl
  · simp [imagQuat_two]
  · rw [imagQuat_three, cart_three, north_three]
    simp

omit hd

lemma halfTurnGen_apply (w : Spinor d) : halfTurnGen w = (w.2, -w.1) := rfl

include hd in
lemma mul_imag_north (w : Spinor d) : mul w (imag (north d)) = halfTurnGen w := by
  apply quat_injective hd
  rw [quat_mul hd, quat_imag hd, imagQuat_north hd]
  ext <;> simp [quat_apply, halfTurnGen_apply]

include hd in
lemma halfTurnGen_mul (w v : Spinor d) : halfTurnGen (mul w v) = mul w (halfTurnGen v) := by
  rw [← mul_imag_north hd, Spinor.mul_assoc hd, mul_imag_north hd]

protected lemma mul_comm_two (w v : Spinor 2) : mul w v = mul v w := by
  rw [mul_apply, mul_apply]
  congr 1
  ext <;> simp [imI_quat_two, imJ_quat_two] <;> ring

end

/-! ## Spinor frame -/

open Real
local notation "End" d:arg => V d →L[ℝ] V d
variable {w v : Spinor d}

section
variable {a : Biv d}

lemma frame_apply (w : Spinor d) (x : V d) :
    w.frame x = ofCart d (quat w * cart x * (quat w)⁻¹) := rfl

@[simp] lemma frame_zero : frame (0 : Spinor d) = 0 := by
  ext x : 1
  simp [frame_apply]

private lemma rotFormula {q x y z : ℍ} (hy : q * x - x * q = (2 : ℝ) • y)
    (hz : q * y - y * q = (2 : ℝ) • z) :
    q * x * star q = Quaternion.normSq q • x + (2 * q.re) • y + (2 : ℝ) • z := by
  have hy' : x * star q - star q * x = (2 : ℝ) • y := by
    rw [Quaternion.star_eq_two_re_sub, mul_sub, sub_mul, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul, ← hy]
    abel
  have h₁ : q * x * star q - Quaternion.normSq q • x = (2 : ℝ) • (y * star q) := by
    rw [← smul_mul_assoc, ← hy, sub_mul, _root_.mul_assoc x, Quaternion.self_mul_star,
      Quaternion.mul_coe_eq_smul]
  have h₂ : q * x * star q - Quaternion.normSq q • x = (2 : ℝ) • (q * y) := by
    rw [← mul_smul_comm, ← hy', mul_sub, ← _root_.mul_assoc, ← _root_.mul_assoc q (star q),
      Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul]
  have he : (2 * q.re) • y = y * q + y * star q := by
    rw [← Quaternion.mul_coe_eq_smul, ← Quaternion.self_add_star', mul_add]
  vector [h₁, h₂, hz, he]

include hd

private lemma rotCart (hw : w ≠ 0) (x : V d) :
    quat w * cart x * (quat w)⁻¹ =
      cart (x + (2 * re w / dot w w) • spin (im w) x +
        (2 / dot w w) • spin (im w) (spin (im w) x)) := by
  rw [Quaternion.inv_def, mul_smul_comm,
    rotFormula (quat_cart_comm hd w x) (quat_cart_comm hd w _),
    normSq_quat hd, re_quat]
  vector [dot_self_pos hw]

lemma frame_rodrigues (hw : w ≠ 0) (x : V d) :
    w.frame x = x + (2 * re w / dot w w) • spin (im w) x +
      (2 / dot w w) • spin (im w) (spin (im w) x) := by
  rw [frame_apply, rotCart hd hw, ofCart_cart hd]

lemma frame_eq (hw : w ≠ 0) :
    w.frame = 1 + (2 * re w / dot w w) • spin (im w) +
      (2 / dot w w) • (spin (im w) * spin (im w)) :=
  DFunLike.ext _ _ (frame_rodrigues hd hw)

lemma cart_frame (w : Spinor d) (x : V d) :
    cart (w.frame x) = quat w * cart x * (quat w)⁻¹ := by
  by_cases hw : w = 0
  · simp [hw]
  rw [frame_apply, rotCart hd hw, ofCart_cart hd]

lemma cart_frame_mul_quat (w : Spinor d) (x : V d) :
    cart (w.frame x) * quat w = quat w * cart x := by
  by_cases hw : w = 0
  · simp [hw]
  rw [cart_frame hd, _root_.mul_assoc, inv_mul_cancel₀ (quat_ne_zero hd hw), _root_.mul_one]

lemma frame_mul (w v : Spinor d) : frame (mul w v) = w.frame * v.frame := by
  ext x : 1
  change frame (mul w v) x = frame w (frame v x)
  apply cart_injective hd
  rw [cart_frame hd, quat_mul hd, cart_frame hd, cart_frame hd, mul_inv_rev]
  simp only [_root_.mul_assoc]

lemma frame_eq_one_iff (hw : w ≠ 0) : w.frame = 1 ↔ im w = 0 := by
  rw [frame_eq hd hw]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have e := congrArg cayleyDen h
  rw [cayleyDen_rodrigues, cayleyDen_one, sub_eq_self, mul_eq_zero] at e
  have := e.resolve_left (div_ne_zero (by norm_num) (dot_self_pos hw).ne')
  simpa using this

lemma frame_one : frame (one d) = 1 :=
  (frame_eq_one_iff hd (ne_zero_of_unit (dot_one hd))).mpr (im_one hd)

lemma frame_real {r : ℝ} (hr : r ≠ 0) : frame (r • one d) = 1 :=
  (frame_eq_one_iff hd (smul_ne_zero hr (ne_zero_of_unit (dot_one hd)))).mpr
    (by rw [clm_smul, im_one hd, smul_zero])

lemma frame_smul {r : ℝ} (hr : r ≠ 0) (w : Spinor d) : frame (r • w) = w.frame := by
  simpa only [frame_real hd hr, mul_smul_left, Spinor.one_mul hd, _root_.one_mul]
    using frame_mul hd (r • one d) w

lemma frame_neg (w : Spinor d) : frame (-w) = frame w := by
  simpa only [neg_one_smul] using frame_smul hd (neg_ne_zero.mpr (one_ne_zero' ℝ)) w

lemma cayleyDen_frame (hw : w ≠ 0) : cayleyDen w.frame = 2 * (re w) ^ 2 / dot w w := by
  rw [frame_eq hd hw, cayleyDen_rodrigues]
  vector [dot_self_pos hw, dot_self_decomp hd w]

omit hd

/-- Normalize to unit spinor. -/
@[expose] def toUnit (w : Spinor d) : Spinor d :=
  (√(dot w w))⁻¹ • w

lemma dot_toUnit (hw : w ≠ 0) : dot w.toUnit w.toUnit = 1 := by
  rw [toUnit, dot_smul_self, inv_pow, sq_sqrt (dot_self_nonneg _),
    inv_mul_cancel₀ (dot_self_pos hw).ne']

include hd

lemma frame_toUnit (w : Spinor d) : frame w.toUnit = w.frame := by
  by_cases hw : w = 0
  · simp [toUnit, hw]
  exact frame_smul hd (inv_ne_zero (Real.sqrt_pos_of_pos (dot_self_pos hw)).ne') _

omit hd

/-! ### Axis-angle -/

/-- Spinor lift of `turn`, for unit axis. -/
@[expose] def rot (a : Biv d) (θ : ℝ) : Spinor d :=
  cos (θ / 2) • one d + sin (θ / 2) • imag a

@[simp] lemma rot_zero (a : Biv d) : rot a 0 = one d := by simp [rot]

include hd

lemma re_rot (a : Biv d) (θ : ℝ) : re (rot a θ) = cos (θ / 2) := by
  simp [rot, re_one hd, re_imag hd]

lemma im_rot (a : Biv d) (θ : ℝ) : im (rot a θ) = sin (θ / 2) • a := by
  simp [rot, im_one hd, im_imag hd]

lemma dot_rot (ha : ‖a‖ = 1) (θ : ℝ) : dot (rot a θ) (rot a θ) = 1 := by
  rw [dot_self_decomp hd, re_rot hd, im_rot hd, norm_smul, ha, mul_one,
    Real.norm_eq_abs, sq_abs, cos_sq_add_sin_sq]

lemma frame_rot (ha : ‖a‖ = 1) (θ : ℝ) : frame (rot a θ) = turn a θ := by
  have h := dot_rot hd ha θ
  ext x : 1
  rw [frame_rodrigues hd (ne_zero_of_unit h), h, re_rot hd, im_rot hd, turn_apply]
  have hs := sin_two_mul (θ / 2)
  have hc := cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs hc
  vector [hs, hc]

lemma rot_add (ha : ‖a‖ = 1) (θ φ : ℝ) :
    rot a (θ + φ) = mul (rot a θ) (rot a φ) := by
  unfold rot
  rw [add_div, sin_add, cos_add]
  vector [Spinor.one_mul hd (one d), Spinor.one_mul hd (imag a),
    Spinor.mul_one hd (imag a), imag_mul_self hd a, ha]

lemma exists_rot (hw : dot w w = 1) :
    ∃ a : Biv d, ‖a‖ = 1 ∧ ∃ θ, w = rot a θ := by
  obtain ⟨a, ha, he⟩ : ∃ a : Biv d, ‖a‖ = 1 ∧ ‖im w‖ • a = im w := by
    by_cases h : im w = 0
    · exact ⟨north d, norm_north hd, by simp [h]⟩
    exact ⟨_, norm_unitDir h, norm_smul_unitDir _⟩
  rw [dot_self_decomp hd] at hw
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin hw
  refine ⟨a, ha, θ * 2, ?_⟩
  rw [rot, mul_div_cancel_right₀ _ (two_ne_zero' ℝ), hc, hs, ← clm_smul, he, decomp hd]

lemma isRot_frame (hw : w ≠ 0) : IsRot w.frame := by
  obtain ⟨a, ha, θ, h⟩ := exists_rot hd (dot_toUnit hw)
  rw [← frame_toUnit hd, h, frame_rot hd ha]
  exact isRot_turn hd ha θ

/-! ### Double cover -/

lemma frame_bar (w : Spinor d) : frame (bar w) = vadj w.frame := by
  by_cases hw : w = 0
  · simp [hw]
  have h := (isRot_frame hd hw).isOrth
  calc frame (bar w)
    _ = frame (bar w) * (frame w * vadj w.frame) := by rw [h.mul_vadj, _root_.mul_one]
    _ = vadj w.frame := by
      rw [← _root_.mul_assoc, ← frame_mul hd, bar_mul_self hd,
        frame_real hd (dot_self_pos hw).ne', _root_.one_mul]

lemma exists_unit_frame {R : End d} (hR : IsRot R) :
    ∃ w : Spinor d, dot w w = 1 ∧ w.frame = R := by
  obtain ⟨a, ha, θ, rfl⟩ := hR.exists_turn hd
  exact ⟨_, dot_rot hd ha θ, frame_rot hd ha θ⟩

lemma exists_frame_I {R : End d} (hR : IsRot R) {j : ℝ} (hj : 0 < j) :
    ∃ w : Spinor d, w ≠ 0 ∧ w.frame = R ∧ w.I = j := by
  obtain ⟨w, hw, rfl⟩ := exists_unit_frame hd hR
  have h : 0 < √(4 * j) := by positivity
  refine ⟨_, smul_ne_zero h.ne' (ne_zero_of_unit hw), frame_smul hd h.ne' w, ?_⟩
  rw [I_smul, I, sq_sqrt (by positivity), hw]
  ring

lemma im_mul_bar_eq_zero (hw : w ≠ 0) (hv : v ≠ 0) (h : w.frame = v.frame) :
    im (mul w (bar v)) = 0 := by
  apply (frame_eq_one_iff hd (mul_ne hd hw (bar_ne hd hv))).mp
  rw [frame_mul hd, frame_bar hd, h, (isRot_frame hd hv).isOrth.mul_vadj]

lemma proportional_of_frame_eq (hw : w ≠ 0) (hv : v ≠ 0) (h : w.frame = v.frame) :
    dot v v • w = dot w v • v := by
  have he : mul w (bar v) = dot w v • one d := by
    simpa only [im_mul_bar_eq_zero hd hw hv h, clm_zero, add_zero, re_mul_bar hd] using
      (decomp hd (mul w (bar v))).symm
  have e := (Spinor.mul_assoc hd w (bar v) v).symm
  rwa [he, mul_smul_left, Spinor.one_mul hd, bar_mul_self hd, clm_smul, Spinor.mul_one hd] at e

lemma eq_or_neg (h : w.frame = v.frame) (hI : w.I = v.I) : w = v ∨ w = -v := by
  have he : dot w w = dot v v := by
    rw [I, I, div_left_inj' (by norm_num : (4 : ℝ) ≠ 0)] at hI
    exact hI
  by_cases hv : v = 0
  · subst v
    simpa using he
  have hv' := dot_self_pos hv
  have hw : w ≠ 0 := ne_zero_left_of_dot (he ▸ hv'.ne')
  have hp := proportional_of_frame_eq hd hw hv h
  have hs : (dot v v) ^ 2 = (dot w v) ^ 2 := by
    vector [congrArg (dot w) hp, he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with e | e
  · left; vector [hp, e, hv']
  · right; vector [hp, e, hv']

lemma eq_of_pos {u : Spinor d} (hw : 0 < dot u w) (hv : 0 < dot u v)
    (h : w.frame = v.frame) (hI : w.I = v.I) : w = v := by
  rcases eq_or_neg hd h hI with r | r
  · exact r
  rw [r, clm_neg, neg_pos] at hw
  exact (hw.not_gt hv).elim

lemma cayleyDen_frame_rel_ne_iff (hw : w ≠ 0) (hv : v ≠ 0) :
    cayleyDen (v.frame * vadj w.frame) ≠ 0 ↔ dot w v ≠ 0 := by
  have h := mul_ne hd hv (bar_ne hd hw)
  rw [← frame_bar hd, ← frame_mul hd, cayleyDen_frame hd h, re_mul_bar hd, dot_comm v w]
  simp [div_eq_zero_iff, (dot_self_pos h).ne']

/-! ### Equivariance and angular momentum -/

lemma norm_pole (hw : w ≠ 0) : ‖w.pole‖ = 1 :=
  ((isRot_frame hd hw).isOrth.norm_wedgeMap _).trans (norm_north hd)

lemma pole_mul (w v : Spinor d) : pole (mul w v) = wedgeMap w.frame v.pole := by
  rw [pole, frame_mul hd, wedgeMap_mul]
  rfl

lemma pole_smul {r : ℝ} (hr : r ≠ 0) (w : Spinor d) : pole (r • w) = w.pole := by
  rw [pole, frame_smul hd hr, pole]

omit hd in
lemma pole_two {w : Spinor 2} (hw : w ≠ 0) : w.pole = north 2 := by
  rw [pole, (isRot_frame (.inl rfl) hw).wedgeMap_two]
  rfl

omit hd in
@[simp] lemma J_zero : J (0 : Spinor d) = 0 := by simp [J]

lemma norm_J (w : Spinor d) : ‖w.J‖ = w.I := by
  by_cases hw : w = 0
  · simp [hw]
  rw [J, norm_smul, norm_pole hd hw, _root_.mul_one, Real.norm_eq_abs,
    abs_of_nonneg (I_nonneg w)]

lemma J_mul (w v : Spinor d) :
    J (mul w v) = dot w w • wedgeMap w.frame v.J := by
  rw [J, I_mul hd, pole_mul hd, mul_smul, J, clm_smul]

lemma J_smul (r : ℝ) (w : Spinor d) : J (r • w) = r ^ 2 • w.J := by
  by_cases hr : r = 0
  · simp [hr]
  rw [J, pole_smul hd hr, I_smul, mul_smul, J]

lemma J_neg (w : Spinor d) : J (-w) = w.J := by simpa using J_smul hd (-1) w

lemma mul_imag (w : Spinor d) (a : Biv d) :
    mul w (imag a) = mul (imag (wedgeMap w.frame a)) w := by
  by_cases hw : w = 0
  · simp [hw]
  have h := isRot_frame hd hw
  rcases hd with rfl | rfl
  · rw [h.wedgeMap_two]
    exact Spinor.mul_comm_two ..
  · apply quat_injective (.inr rfl)
    rw [quat_mul (.inr rfl), quat_mul (.inr rfl), quat_imag (.inr rfl),
      quat_imag (.inr rfl), h.wedgeMap_three, imagQuat_three, imagQuat_three]
    exact (cart_frame_mul_quat (.inr rfl) w a).symm

lemma imag_pole_mul (w : Spinor d) : mul (imag w.pole) w = halfTurnGen w := by
  rw [pole, ← mul_imag hd, mul_imag_north hd]

lemma J_eq (w : Spinor d) :
    w.J = (4⁻¹ : ℝ) • im (mul (halfTurnGen w) (bar w)) := by
  rw [← imag_pole_mul hd, Spinor.mul_assoc hd, mul_bar_self hd, clm_smul, Spinor.mul_one hd,
    clm_smul, im_imag hd, smul_smul, ← div_eq_inv_mul]
  rfl

lemma inner_J (a : Biv d) (w : Spinor d) :
    ⟪a, w.J⟫ = dot (mul (imag a) w) (halfTurnGen w) / 4 := by
  rw [J_eq hd, real_inner_smul_right, ← dot_imag, dot_mul_right hd, div_eq_inv_mul]

omit hd

/-! ### Yaw -/

lemma yaw_apply (θ : ℝ) (w : Spinor d) :
    yaw θ w = cos (θ / 2) • w + sin (θ / 2) • halfTurnGen w := rfl

@[simp] lemma yaw_zero : yaw (d := d) 0 = 1 := by
  refine DFunLike.ext _ _ fun w => ?_
  simp [yaw_apply]

lemma yaw_add_two_pi (θ : ℝ) : yaw (d := d) (θ + 2 * π) = -yaw θ := by
  refine DFunLike.ext _ _ fun w => ?_
  simp only [neg_apply, yaw_apply, show (θ + 2 * π) / 2 = θ / 2 + π by ring,
    cos_add_pi, sin_add_pi, neg_smul, neg_add]

include hd

lemma yaw_eq (θ : ℝ) (w : Spinor d) : yaw θ w = mul w (rot (north d) θ) := by
  rw [rot, clm_add, clm_smul, clm_smul, Spinor.mul_one hd, mul_imag_north hd, yaw_apply]

lemma yaw_mul (θ : ℝ) (w v : Spinor d) : yaw θ (mul w v) = mul w (yaw θ v) := by
  rw [yaw_eq hd, yaw_eq hd, Spinor.mul_assoc hd]

lemma frame_yaw (θ : ℝ) (w : Spinor d) :
    frame (yaw θ w) = w.frame * azimuth d θ := by
  rw [yaw_eq hd, frame_mul hd, frame_rot hd (norm_north hd), azimuth]

lemma pole_yaw (θ : ℝ) (w : Spinor d) : pole (yaw θ w) = w.pole := by
  rw [pole, frame_yaw hd, wedgeMap_mul, mul_apply_eq_comp,
    wedgeMap_azimuth_north hd, pole]

lemma dot_yaw (θ : ℝ) (w v : Spinor d) :
    dot (yaw θ w) (yaw θ v) = dot w v := by
  rw [yaw_eq hd, yaw_eq hd, dot_mul_mul_right hd, dot_rot hd (norm_north hd), _root_.one_mul]

lemma I_yaw (θ : ℝ) (w : Spinor d) : I (yaw θ w) = w.I := by rw [I, dot_yaw hd, I]

lemma J_yaw (θ : ℝ) (w : Spinor d) : J (yaw θ w) = w.J := by rw [J, I_yaw hd, pole_yaw hd, J]

lemma yaw_add (θ φ : ℝ) (w : Spinor d) : yaw (θ + φ) w = yaw θ (yaw φ w) := by
  rw [yaw_eq hd, yaw_eq hd, yaw_eq hd, Spinor.mul_assoc hd, add_comm,
    rot_add hd (norm_north hd)]

end

/-!
## Spinor charts and meridians

Read spinors from frame and action by an explicit local formula.
Lift shortest rotations between two directions. Also: horizontally
aligned spinors (nonzero dot product, zero symplectic pairing) have
frames related by shortest rotation of poles (in space).
-/

include hd

lemma re_one_add_imag (a : Biv d) : re (one d + imag a) = 1 := by
  simp [re_one hd, re_imag hd]

lemma dot_one_add_imag (a : Biv d) :
    dot (one d + imag a) (one d + imag a) = 1 + ‖a‖ ^ 2 := by
  rw [dot_self_decomp hd, re_one_add_imag hd, clm_add, im_one hd, im_imag hd, zero_add, one_pow]

omit hd in
lemma ne_zero_of_re {w : Spinor d} (h : re w ≠ 0) : w ≠ 0 := ne_zero_right_of_dot h

lemma one_add_imag_ne (a : Biv d) : one d + imag a ≠ 0 :=
  ne_zero_of_re (by rw [re_one_add_imag hd]; exact one_ne_zero)

lemma frame_one_add_imag (a : Biv d) :
    frame (one d + imag a) = cayleyRot a := by
  ext x : 1
  rw [cayleyRot_apply, frame_rodrigues hd (one_add_imag_ne hd a), re_one_add_imag hd,
    dot_one_add_imag hd,
    clm_add, im_one hd, im_imag hd, zero_add, _root_.mul_one, smul_add, add_assoc]

lemma frame_of_re (h : re w ≠ 0) :
    w.frame = cayleyRot ((re w)⁻¹ • im w) := by
  rw [← frame_one_add_imag hd, ← frame_smul hd h (one d + _),
    smul_add, clm_smul, smul_inv_smul₀ h, decomp hd]

lemma cayley_eq (a : Biv d) : cayley a = toUnit (one d + imag a) := by
  rw [cayley, toUnit, dot_one_add_imag hd]

lemma dot_cayley (a : Biv d) : dot (cayley a) (cayley a) = 1 := by
  rw [cayley_eq hd]
  exact dot_toUnit (one_add_imag_ne hd a)

lemma frame_cayley (a : Biv d) : frame (cayley a) = cayleyRot a := by
  rw [cayley_eq hd, frame_toUnit hd, frame_one_add_imag hd]

lemma re_cayley_pos (a : Biv d) : 0 < re (cayley a) := by
  rw [cayley, clm_smul, re_one_add_imag hd, smul_eq_mul, _root_.mul_one]
  positivity

omit hd in
@[simp] lemma cayley_zero : cayley (0 : Biv d) = one d := by simp [cayley]

variable {R : End d} {j : ℝ}

lemma I_read (hw : w ≠ 0) (R : End d) (hj : 0 < j) : I (read w R j) = j := by
  rw [read, I_smul, I_mul hd, dot_cayley hd, _root_.one_mul, sq_sqrt (div_pos hj (I_pos hw)).le,
    div_mul_cancel₀ _ (I_pos hw).ne']

lemma frame_read (hw : w ≠ 0) (hR : IsRot R) (h : cayleyDen (R * vadj w.frame) ≠ 0)
    (hj : 0 < j) : frame (read w R j) = R := by
  have hw' := isRot_frame hd hw
  rw [read, frame_smul hd (sqrt_pos_of_pos (div_pos hj (I_pos hw))).ne', frame_mul hd,
    frame_cayley hd, (hR.mul hw'.vadj).cayleyRot_cayleyInv hd h,
    _root_.mul_assoc, hw'.isOrth.vadj_mul, _root_.mul_one]

lemma dot_read_pos (hw : w ≠ 0) (R : End d) (hj : 0 < j) : 0 < dot w (read w R j) := by
  rw [read, clm_smul, smul_eq_mul]
  refine mul_pos (sqrt_pos_of_pos (div_pos hj (I_pos hw))) ?_
  nth_rw 1 [← Spinor.one_mul hd w]
  rw [dot_mul_mul_right hd]
  exact mul_pos (dot_self_pos hw) (re_cayley_pos hd _)

lemma read_frame (h : 0 < dot w v) : read w v.frame v.I = v := by
  have hw := ne_zero_left_of_dot h.ne'
  have hv := ne_zero_right_of_dot h.ne'
  have hj := I_pos hv
  exact eq_of_pos hd (dot_read_pos hd hw _ hj) h
    (frame_read hd hw (isRot_frame hd hv) ((cayleyDen_frame_rel_ne_iff hd hw hv).mpr h.ne') hj)
    (I_read hd hw _ hj)

/-! ### Shortest rotations -/

section
variable {x y : V d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 < 1 + ⟪x, y⟫)

include h

lemma re_shortest_pos : 0 < re (shortest x y) := by
  unfold shortest
  simp only [clm_smul, clm_add, re_one hd, re_imag hd, smul_eq_mul, _root_.mul_one, add_zero]
  positivity

include hx hy

lemma dot_shortest : dot (shortest x y) (shortest x y) = 1 := by
  simp only [shortest, dot_smul_self]
  have hp : 0 < 2 * (1 + ⟪x, y⟫) := by positivity
  rw [inv_pow, sq_sqrt hp.le, inv_mul_eq_one₀ hp.ne', dot_self_decomp hd]
  simp only [clm_smul, clm_add, re_one hd, re_imag hd, smul_eq_mul, im_one hd, im_imag hd,
    smul_zero, zero_add, norm_wedge_sq, hx, hy]
  ring

lemma frame_shortest : frame (shortest x y) = shortestRot x y := by
  have hp : 0 < (√(2 * (1 + ⟪x, y⟫)))⁻¹ := by positivity
  simp only [shortest]
  rw [frame_smul hd hp.ne', shortestRot_eq_cayleyRot hx hy, ← frame_one_add_imag hd,
    ← frame_smul hd h.ne' (one d + _), smul_add, clm_smul, smul_inv_smul₀ h.ne']

end

omit hd in
lemma shortest_self {x : V d} (hx : ‖x‖ = 1) : shortest x x = one d := by
  simp only [shortest, real_inner_self_eq_norm_sq, hx, one_pow, one_add_one_eq_two, ← sq,
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), wedge_self, clm_zero, add_zero]
  exact inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) _

section
variable {p : Biv d} (hp : ‖p‖ = 1) (h : 0 < 1 + ⟪north d, p⟫)
include h

lemma re_meridian_pos : 0 < re (meridian p) := by
  rcases hd with rfl | rfl
  · exact (re_one (.inl rfl)).symm ▸ zero_lt_one
  · exact re_shortest_pos (.inr rfl) h

include hp

lemma dot_meridian : dot (meridian p) (meridian p) = 1 := by
  rcases hd with rfl | rfl
  · exact dot_one (.inl rfl)
  · exact dot_shortest (.inr rfl) (norm_north (.inr rfl)) hp h

lemma pole_meridian : pole (meridian p) = p := by
  have hp' := ne_zero_of_unit (dot_meridian hd hp h)
  rcases hd with rfl | rfl
  · rw [pole_two hp']
    rw [norm_biv_two] at hp
    rw [inner_biv_two, north_two_apply, _root_.one_mul] at h
    apply biv_two_ext
    rw [north_two_apply]
    rcases abs_choice (p 0) with h' | h' <;> linarith
  · have hd : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := .inr rfl
    rw [pole, (isRot_frame hd hp').wedgeMap_three]
    change frame (@shortest 3 _ _) _ = p
    have hn := norm_north hd
    rw [frame_shortest hd hn hp h]
    exact shortestRot_apply_self hn hp h.ne'

end

lemma meridian_north : meridian (north d) = one d := by
  rcases hd with rfl | rfl
  · rfl
  · exact @shortest_self 3 _ (norm_north (.inr rfl))

/-! ### Horizontal pairs -/

lemma inner_pole_im (w v : Spinor d) :
    ⟪w.pole, im (mul v (bar w))⟫ = dot (halfTurnGen w) v := by
  rw [← dot_imag, ← imag_pole_mul hd, dot_mul_right hd]

lemma pole_rel (hw : w ≠ 0) (v : Spinor d) :
    wedgeMap (frame (mul v (bar w))) w.pole = v.pole := by
  rw [pole, ← mul_apply_eq_comp, ← wedgeMap_mul, frame_mul hd, frame_bar hd,
    _root_.mul_assoc, (isRot_frame hd hw).isOrth.vadj_mul, _root_.mul_one, pole]

omit hd

private theorem hd₃ : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := .inr rfl

lemma cayleyRot_shortest {x y : V 3} {a : Biv 3} (hx : ‖x‖ = 1) (h : ⟪x, a⟫ = 0)
    (e : cayleyRot a x = y) :
    0 < 1 + ⟪x, y⟫ ∧ cayleyRot a = shortestRot x y := by
  have hy : ‖y‖ = 1 := by rw [← e, (isRot_cayleyRot hd₃ a).norm_map, hx]
  rw [cayleyRot_apply, spin_sq_three, spin_three] at e
  have hx' : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have h₁ : 1 + ⟪x, y⟫ = 2 / (1 + ‖a‖ ^ 2) := by
    rw [← e]
    vector [h, hx', inner_wedge_right a x, show 1 + ‖a‖ ^ 2 ≠ 0 by positivity]
  have hp : 0 < 1 + ⟪x, y⟫ := by rw [h₁]; positivity
  have h₂ : wedge x y = (1 + ⟪x, y⟫) • a := by
    rw [h₁, ← e]
    vector [h, hx', wedge_self x, wedge_wedge' x a x]
  exact ⟨hp, by rw [shortestRot_eq_cayleyRot hx hy, h₂, inv_smul_smul₀ hp.ne']⟩

lemma frame_horizontal_three {w v : Spinor 3} (h : dot w v ≠ 0)
    (h₀ : dot (halfTurnGen w) v = 0) :
    0 < 1 + ⟪w.pole, v.pole⟫ ∧
    v.frame = @shortestRot 3 w.pole v.pole * w.frame := by
  have hw := ne_zero_left_of_dot h
  have hr : re (mul v (bar w)) ≠ 0 := by rwa [re_mul_bar hd₃, dot_comm]
  have e := pole_rel hd₃ hw v
  rw [(isRot_frame hd₃ (ne_zero_of_re hr)).wedgeMap_three, frame_of_re hd₃ hr] at e
  obtain ⟨hp, he⟩ := cayleyRot_shortest (norm_pole hd₃ hw)
    (by rw [real_inner_smul_right, inner_pole_im hd₃, h₀, mul_zero]) e
  refine ⟨hp, ?_⟩
  rw [← he, ← frame_of_re hd₃ hr, frame_mul hd₃, frame_bar hd₃, _root_.mul_assoc,
    (isRot_frame hd₃ hw).isOrth.vadj_mul, _root_.mul_one]

lemma frame_horizontal_two {w v : Spinor 2} (h : dot w v ≠ 0)
    (h₀ : dot (halfTurnGen w) v = 0) :
    v.frame = w.frame := by
  have hd : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3 := .inl rfl
  have hw := ne_zero_left_of_dot h
  have hv := ne_zero_right_of_dot h
  rw [← inner_pole_im hd, pole_two hw, inner_biv_two, north_two_apply, _root_.one_mul] at h₀
  have e := (frame_eq_one_iff hd (mul_ne hd hv (bar_ne hd hw))).mpr (biv_two_ext h₀)
  rw [frame_mul hd, frame_bar hd] at e
  calc v.frame
      = v.frame * (vadj w.frame * w.frame) := by
        rw [(isRot_frame hd hw).isOrth.vadj_mul, _root_.mul_one]
    _ = w.frame := by rw [← _root_.mul_assoc, e, _root_.one_mul]

end OAI.MathematicalPhysics.NewtonianGravity.Spinor
