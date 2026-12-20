module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Lane
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lane API
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM


namespace Weighted

variable {ι : Type*}

abbrev Space (w : ι → ℝ) := EuclideanSpace ℝ {i // 0 < w i}

def pack (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] Space w where
  toFun f := .toLp 2 (fun i ↦ √(w i) * f i)
  map_add' f g := by ext i; exact mul_add _ _ _
  map_smul' t f := by ext i; exact mul_left_comm _ _ _

def read (w : ι → ℝ) : Space w →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : 0 < w i then x ⟨i, h⟩ / √(w i) else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp [add_div]
  map_smul' t x := by ext i; simp [mul_div_assoc]

theorem pack_apply (w : ι → ℝ) (f : ι → ℝ) (i) :
    pack w f i = √(w i) * f i := rfl

theorem read_apply (w : ι → ℝ) (x : Space w) (i) :
    read w x i = if h : 0 < w i then x ⟨i, h⟩ / √(w i) else 0 := rfl

@[simp] theorem pack_read (w : ι → ℝ) (x : Space w) : pack w (read w x) = x := by
  ext i
  rw [pack_apply, read_apply, dite_eq_left i.prop, mul_div_cancel₀ _ (Real.sqrt_pos.2 i.prop).ne']

theorem read_pack_apply {w : ι → ℝ} (f : ι → ℝ) {i} (hi : 0 < w i) :
    read w (pack w f) i = f i := by
  rw [read_apply, dite_eq_left hi, pack_apply, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hi).ne']

theorem read_pack {w : ι → ℝ} (hw : ∀ i, 0 < w i) (f : ι → ℝ) :
    read w (pack w f) = f := funext fun i ↦ read_pack_apply f (hw i)

theorem pack_eq {w : ι → ℝ} {f g : ι → ℝ} :
    pack w f = pack w g ↔ ∀ i, 0 < w i → f i = g i := by
  constructor
  · intro h i hi
    rw [← read_pack_apply f hi, ← read_pack_apply g hi, h]
  · intro h
    ext i
    rw [pack_apply, pack_apply, h _ i.prop]

variable [Fintype ι] {w : ι → ℝ}

theorem inner_pack (hw : ∀ i, 0 ≤ w i) (f g : ι → ℝ) :
    ⟪pack w f, pack w g⟫ = ∑ i, w i * (f i * g i) := by
  rw [PiLp.inner_apply, ← Finset.sum_filter_of_ne (p := fun i ↦ 0 < w i),
    Finset.sum_subtype _ (p := fun i ↦ 0 < w i) (by simp)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [pack_apply, pack_apply, Real.inner_apply]
    linear_combination f i * g i * Real.sq_sqrt (hw i)
  · intro i _ hi
    exact lt_of_le_of_ne (hw i) (left_ne_zero_of_mul hi).symm

theorem inner_read (hw : ∀ i, 0 ≤ w i) (x y : Space w) :
    ∑ i, w i * (read w x i * read w y i) = ⟪x, y⟫ := by
  rw [← inner_pack hw, pack_read, pack_read]

theorem norm_pack_sq (hw : ∀ i, 0 ≤ w i) (f : ι → ℝ) :
    ‖pack w f‖ ^ 2 = ∑ i, w i * f i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pack hw]
  simp_rw [sq]

end Weighted

namespace LaneData

variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)

local notation "H" => Fin r → ℝ
local notation "P" => (Fin r → ℝ) × (Fin r → ℝ)

section
omit [Fintype Λ]

abbrev U := Weighted.Space d.w
abbrev pack := Weighted.pack d.w
abbrev read := Weighted.read d.w

/-- Bilinear presentation of `raw`. -/
def rawBi : (H) →ₗ[ℝ] (H) →ₗ[ℝ] (Λ → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ d.raw (x, y))
    (by intros; ext; simp [raw, PermCharge.slope, add_mul, Finset.sum_add_distrib, add_div])
    (by intros; ext; simp [raw, PermCharge.slope, mul_assoc, ← Finset.mul_sum, mul_div_assoc])
    (by intros; ext; simp [raw, PermCharge.slope, mul_add, Finset.sum_add_distrib, add_div])
    (by
      intro a x y; ext
      simp [raw, PermCharge.slope, mul_left_comm _ a, ← Finset.mul_sum, mul_div_assoc])

theorem rawBi_apply (x y) : d.rawBi x y = d.raw (x, y) := rfl

end

def center : (Λ → ℝ) →ₗ[ℝ] (Λ → ℝ) where
  toFun f i := if d.centered then f i - ∑ j, d.w j * f j else f i
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    split
    · ring
    · rfl
  map_smul' a f := by
    ext i
    simp [mul_left_comm _ a, ← Finset.mul_sum, mul_sub]

theorem center_apply (f i) :
    d.center f i = if d.centered then f i - ∑ j, d.w j * f j else f i := rfl

theorem center_raw (z) : d.center (d.raw z) = d.c z := rfl

/-- Bilinear presentation of `c`. -/
def cBi : (H) →ₗ[ℝ] (H) →ₗ[ℝ] (Λ → ℝ) := d.rawBi.compr₂ d.center

theorem cBi_apply (x y) : d.cBi x y = d.c (x, y) := rfl

def cxy : (H) →ₗ[ℝ] (H) →ₗ[ℝ] d.U := d.cBi.compr₂ d.pack

def slope (z : P) : d.U := d.pack (d.c z)

theorem cxy_apply (x y) : d.cxy x y = d.slope (x, y) := rfl

theorem pack_polar (z u) :
    d.pack (d.polar z u) = (2⁻¹ : ℝ) • (d.cxy z.1 u.2 + d.cxy u.1 z.2) := by
  rw [cxy_apply, cxy_apply, slope, slope, ← map_add, ← map_smul]
  congr 1
  ext i
  simp [polar, div_eq_inv_mul]

def moment (j : ℕ) (u : d.U) : ℝ :=
  ∑ i, d.w i * d.read u i ^ (2*j+2)

theorem moment_smul (j : ℕ) (t : ℝ) (u : d.U) :
    d.moment j (t • u) = t ^ (2*j+2) * d.moment j u := by
  simp [moment, Finset.mul_sum, mul_pow, mul_left_comm]

def fee (z : P) : ℝ := quart z / r + d.rawSq z

theorem errorScale_eq (z u) :
    d.errorScale z u = d.fee (z.1, u.2) + d.fee (u.1, z.2) := by
  simp only [errorScale, fee, quart]
  ring

@[fun_prop] theorem continuous_moment (j : ℕ) : Continuous (d.moment j) := by
  unfold moment
  have := d.read.continuous_of_finiteDimensional
  fun_prop

omit [Fintype Λ] in
@[fun_prop] theorem continuous_raw : Continuous d.raw := by
  unfold raw PermCharge.slope
  fun_prop

@[fun_prop] theorem continuous_c : Continuous d.c :=
  d.center.continuous_of_finiteDimensional.comp d.continuous_raw

@[fun_prop] theorem continuous_fee : Continuous d.fee := by
  unfold fee quart rawSq dot
  fun_prop

namespace Valid

variable {d} (hd : d.Valid)
include hd

theorem inner_pack (f g) : ⟪d.pack f, d.pack g⟫ = d.dot f g :=
  Weighted.inner_pack hd.nonneg ..

theorem norm_pack (f) : ‖d.pack f‖ ^ 2 = d.dot f f := by
  rw [← real_inner_self_eq_norm_sq, hd.inner_pack]

theorem inner_slope (z u) : ⟪d.slope z, d.slope u⟫ = d.dot (d.c z) (d.c u) :=
  hd.inner_pack ..

theorem model_eq (k z u) :
    d.model k z u =
      ⟪d.slope z, d.slope u⟫ - k * ‖(2⁻¹ : ℝ) • (d.cxy z.1 u.2 + d.cxy u.1 z.2)‖ ^ 2 := by
  rw [model, hd.inner_slope, ← d.pack_polar, hd.norm_pack]

theorem moment_pack (j f) :
    d.moment j (d.pack f) = ∑ i, d.w i * f i ^ (2*j+2) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hd.nonneg i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [Weighted.read_pack_apply _ h]

theorem moment_nonneg (j u) : 0 ≤ d.moment j u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.nonneg i) ((even_two_mul _).add even_two |>.pow_nonneg _)

theorem dot_nonneg (f) : 0 ≤ d.dot f f := by
  rw [← hd.norm_pack]
  exact sq_nonneg _

theorem rawSq_nonneg (z) : 0 ≤ d.rawSq z := hd.dot_nonneg _

omit hd in
private theorem fourth (x : H) : 0 ≤ ∑ i, x i ^ 4 :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem fee_nonneg (z) : 0 ≤ d.fee z := by
  unfold fee quart
  exact add_nonneg (div_nonneg (add_nonneg (fourth _) (fourth _)) (by positivity))
    (hd.rawSq_nonneg _)

theorem errorScale_nonneg (z u) : 0 ≤ d.errorScale z u := by
  rw [d.errorScale_eq]
  exact add_nonneg (hd.fee_nonneg _) (hd.fee_nonneg _)

theorem fee_scale (a b : ℝ) (x y) :
    d.fee (a • x, b • y) ≤ (a^4+b^4) * d.fee (x,y) := by
  have h : d.rawSq (a • x, b • y) = (a*b)^2 * d.rawSq (x,y) := by
    unfold rawSq
    rw [← hd.norm_pack, ← hd.norm_pack, ← d.rawBi_apply,
      map_smul d.rawBi, LinearMap.smul_apply, map_smul (d.rawBi _), ← mul_smul, map_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, d.rawBi_apply]
  unfold fee
  rw [h, mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [quart, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (fourth _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (fourth _))
  · apply mul_le_mul_of_nonneg_right _ (hd.rawSq_nonneg _)
    nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a*b)]

theorem dot_center_le (f) : d.dot (d.center f) (d.center f) ≤ d.dot f f := by
  by_cases hc : d.centered = true
  · let m := ∑ j, d.w j * f j
    have e : d.dot (d.center f) (d.center f) =
        d.dot f f - 2 * m * m + m^2 * ∑ i, d.w i := by
      calc
        _ = ∑ i, (d.w i * (f i * f i) - 2 * m * (d.w i * f i) + m^2 * d.w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have : d.center f i = f i - m := by rw [d.center_apply, ite_eq_left hc]
          rw [this]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [e, hd.sum]
    nlinarith
  · have : d.center f = f := by ext; rw [d.center_apply, ite_eq_right hc]
    rw [this]

theorem norm_slope_le (z) : ‖d.slope z‖ ^ 2 ≤ d.rawSq z := by
  rw [slope, hd.norm_pack]
  exact hd.dot_center_le _

end Valid
end LaneData
end OAI.NumberTheory.BSD.RADCOM
