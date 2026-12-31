module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Oscillator norms over K

* `knorm`: Euclidean norm of a cartesian space
* `kip`: Hermitian pairing on a unitary cartesian space (antilinear first)
* `knorm2`, `kip2`: L² versions

We use these on soft packets (`SoftZ`). `Band` gives simultaneous position
and Fourier bounds with a single exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Pack

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Phase band with equal costs. -/
abbrev Band {A B R S : Type} [Reps A R] [Reps B S]
    [Sub A] [Prices A] [Arcs A] [Zero B] [Arcs B] (p : ℝ) (f : A → B) :=
  PhaseBand p p f

/-- Complex structure compatible with the Euclidean pairing. Use together with
`[IsScalarTower K KC A]`. -/
class UnitaryCart (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Module KC A] : Prop where
  pairZ_I (x y : A) : pairZ (KC.I • x) (KC.I • y) = pairZ x y

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def knorm (x : A) : K := K.sqrt (pairZ x x)

def kip [Module KC A] (x y : A) : KC := KC.mk (pairZ x y) (pairZ (KC.I • x) y)

section

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]

/-- L² norm. -/
def knorm2 (f : E → A) : K := K.sqrt (∫ᶻ x, pairZ (f x) (f x))

/-- L² pairing. -/
def kip2 [Module KC A] (f g : E → A) : KC := ∫ᶻ x, kip (f x) (g x)

end

/-! ## Euclidean norm -/

theorem knorm_nonneg (x : A) : 0 ≤ knorm x := K.sqrt_nonneg _

theorem knorm_sq (x : A) : knorm x ^ 2 = pairZ x x :=
  K.sq_sqrt (pairZ_self_nonneg x)

@[simp] theorem knorm_zero : knorm (0 : A) = 0 := by simp [knorm]
@[simp] theorem knorm_neg (x : A) : knorm (-x) = knorm x := by simp [knorm]
@[simp] theorem knorm_eq_zero {x : A} : knorm x = 0 ↔ x = 0 := by
  rw [← sq_eq_zero_iff, knorm_sq, pairZ_self_eq_zero]

@[simp] theorem knorm_pos {x : A} : 0 < knorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (knorm_nonneg _), ne_comm, Ne, knorm_eq_zero]

theorem knorm_smulK (c : K) (x : A) : knorm (c • x) = |c| * knorm x := by
  rw [knorm, pairZ_smul_left, pairZ_smul_right, ← mul_assoc, ← sq,
    K.sqrt_mul (sq_nonneg c), K.sqrt_sq_eq_abs]
  rfl

theorem abs_pairZ_le (x y : A) : |pairZ x y| ≤ knorm x * knorm y := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (knorm_nonneg _) (knorm_nonneg _)),
    sq_abs, mul_pow, knorm_sq, knorm_sq, pairZ_eq, pairZ_eq, pairZ_eq]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Cart.coord x) (Cart.coord y)

theorem pairZ_le (x y : A) : pairZ x y ≤ knorm x * knorm y :=
  (le_abs_self _).trans (abs_pairZ_le ..)

theorem knorm_add_le (x y : A) : knorm (x+y) ≤ knorm x + knorm y := by
  rw [← sq_le_sq₀ (knorm_nonneg _) (add_nonneg (knorm_nonneg _) (knorm_nonneg _)),
    add_sq, knorm_sq, knorm_sq, knorm_sq, pairZ_add_left, pairZ_add_right, pairZ_add_right,
    pairZ_comm y x]
  linarith only [pairZ_le x y]

@[simp] theorem price_knorm_iff {p : ℝ} {x : A} : Price p (knorm x) ↔ Price p x := by
  rw [← price_pairZ_self (x := knorm x), pairZ_k, ← sq, knorm_sq, price_pairZ_self]

@[simp] theorem high_knorm_iff {p : ℝ} {x : A} : High p (knorm x) ↔ High p x := by
  simp only [High, price_knorm_iff]

@[simp] theorem low_knorm_iff {p : ℝ} {x : A} : Low p (knorm x) ↔ Low p x :=
  not_congr high_knorm_iff

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.knorm {p : ℝ} {x : A} (hx : Price p x) :
    Price p (knorm x) := price_knorm_iff.mpr hx

/-! ## Hermitian pairing -/

section

variable [Module KC A]

@[simp] theorem kip_re (x y : A) : (kip x y).re = pairZ x y := KC.mk_re ..
theorem kip_im (x y : A) : (kip x y).im = pairZ (KC.I • x) y := KC.mk_im ..

theorem kip_add_left (x y z : A) : kip (x + y) z = kip x z + kip y z := by
  ext <;> simp [kip_im, smul_add, pairZ_add_left]

theorem kip_add_right (x y z : A) : kip x (y + z) = kip x y + kip x z := by
  ext <;> simp [kip_im, pairZ_add_right]

@[simp] theorem kip_neg_left (x y : A) : kip (-x) y = -kip x y := by
  ext <;> simp [kip_im]

@[simp] theorem kip_neg_right (x y : A) : kip x (-y) = -kip x y := by
  ext <;> simp [kip_im]

theorem kip_sub_left (x y z : A) : kip (x - y) z = kip x z - kip y z := by
  simp [sub_eq_add_neg, kip_add_left]

theorem kip_sub_right (x y z : A) : kip x (y - z) = kip x y - kip x z := by
  simp [sub_eq_add_neg, kip_add_right]

@[simp] theorem kip_zero_left (x : A) : kip 0 x = 0 := by
  ext <;> simp [kip_im]

@[simp] theorem kip_zero_right (x : A) : kip x 0 = 0 := by
  ext <;> simp [kip_im]

theorem kip_real_right (x : A) (c : K) (y : A) : kip x (c • y) = c • kip x y := by
  ext <;> simp [kip_im, pairZ_smul_right]

theorem kip_I_left (x y : A) : kip (KC.I • x) y = -KC.I * kip x y := by
  ext <;> simp [kip_im, ← mul_smul]

section

variable [UnitaryCart A]

theorem kip_conj_symm (x y : A) : conj (kip y x) = kip x y := by
  ext
  · rw [KC.conj_re, kip_re, kip_re, pairZ_comm]
  · rw [KC.conj_im, kip_im, kip_im, ← UnitaryCart.pairZ_I, ← mul_smul, KC.I_mul_I,
      neg_one_smul, pairZ_neg_left, neg_neg, pairZ_comm]

theorem kip_self (x : A) : kip x x = pairZ x x := by
  ext
  · simp
  · rw [KC.ofK_im]
    have h := congrArg KC.im (kip_conj_symm x x)
    rw [KC.conj_im] at h
    linarith only [h]

theorem kip_real_left (c : K) (x y : A) : kip (c • x) y = c • kip x y := by
  rw [← kip_conj_symm, kip_real_right, KC.smul_def, map_mul, KC.conj_ofK, kip_conj_symm,
    KC.smul_def]

/-- Curried pairing as a real-bilinear map. -/
def kipLinear : A →ₗ[K] A →ₗ[K] KC where
  toFun x :=
    { toFun := kip x
      map_add' := kip_add_right x
      map_smul' := kip_real_right x }
  map_add' x y := LinearMap.ext (kip_add_left x y)
  map_smul' c x := LinearMap.ext (kip_real_left c x)

@[simp] theorem kipLinear_apply (x y : A) : kipLinear x y = kip x y := rfl

variable [IsScalarTower K KC A]

theorem kip_smul_left (c : KC) (x y : A) : kip (c • x) y = conj c * kip x y := by
  have hs (t : K) (z : A) : (t : KC) • z = t • z :=
    IsScalarTower.algebraMap_smul KC t z
  rw [← KC.re_add_im c, add_smul, kip_add_left, mul_smul, hs, hs, kip_real_left,
    kip_real_left, kip_I_left, map_add, map_mul, KC.conj_ofK, KC.conj_ofK, KC.conj_I,
    KC.smul_def, KC.smul_def, add_mul, mul_assoc]

theorem kip_smul_right (x : A) (c : KC) (y : A) : kip x (c • y) = c * kip x y := by
  rw [← kip_conj_symm, kip_smul_left, map_mul, starRingEnd_self_apply, kip_conj_symm]

theorem knorm_smul (c : KC) (x : A) : knorm (c • x) = c.abs * knorm x := by
  apply (sq_eq_sq₀ (knorm_nonneg _) (mul_nonneg c.abs_nonneg (knorm_nonneg _))).mp
  rw [knorm_sq, mul_pow, knorm_sq, KC.sq_abs]
  apply KC.ofK_injective
  rw [KC.ofK_mul, ← kip_self, ← kip_self, kip_smul_right, kip_smul_left,
    ← mul_assoc, KC.mul_conj]

theorem kip_abs_le (x y : A) : (kip x y).abs ≤ knorm x * knorm y := by
  by_cases h : kip x y = 0
  · rw [h, KC.abs_zero]
    exact mul_nonneg (knorm_nonneg _) (knorm_nonneg _)
  apply le_of_mul_le_mul_left _ (KC.abs_pos.mpr h)
  have hh := pairZ_le (kip x y • x) y
  rw [← kip_re, kip_smul_left, mul_comm, KC.mul_conj,
    KC.ofK_re, knorm_smul] at hh
  rw [← sq, KC.sq_abs, ← mul_assoc]
  exact hh

theorem UnitaryCart.priceSMul : PriceSMul KC A :=
  ⟨fun hc hx => price_knorm_iff.mp (by
    rw [knorm_smul]
    exact hc.norm.mul hx.knorm)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.kip {p q : ℝ} {x y : A}
    (hx : Price p x) (hy : Price q y) : Price (p+q) (kip x y) :=
  price_norm_iff.mp ((hx.knorm.mul hy.knorm).of_abs_le (by
    rw [abs_of_nonneg (KC.abs_nonneg _)]
    exact (kip_abs_le ..).trans (le_abs_self _)))

end
end

/-! ## Instances -/

private theorem pairZ_complex (x y : KC) : pairZ x y = x.re * y.re + x.im * y.im := by
  let : Fintype (Cart.Index KC) := inferInstanceAs (Fintype Bool)
  rw [pairZ_eq]
  change (∑ b : Bool, Cart.coord x b * Cart.coord y b) = _
  rw [Fintype.sum_bool]
  exact add_comm _ _

instance : UnitaryCart KC where
  pairZ_I x y := by simp [pairZ_complex, add_comm]

theorem kip_kc (x y : KC) : kip x y = conj x * y := by
  ext
  · simp [pairZ_complex]
  · simp only [kip_im, pairZ_complex, KC.mul_im, KC.conj_re, KC.conj_im, smul_eq_mul, KC.mul_re,
      KC.I_re, KC.I_im]
    ring

@[simp] theorem knorm_kc (x : KC) : knorm x = x.abs := by
  rw [knorm, pairZ_complex, ← sq, ← sq, ← KC.normSq_apply]
  rfl

section Pi

variable {ι : Type} {B : ι → Type}
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] [∀ i, Prices (B i)]
  [∀ i, Arcs (B i)] [∀ i, Cart (B i)] [∀ i, Module KC (B i)]

instance [Finite ι] [∀ i, UnitaryCart (B i)] : UnitaryCart (∀ i, B i) where
  pairZ_I x y := by
    let := Fintype.ofFinite ι
    rw [pairZ_pi, pairZ_pi]
    exact Finset.sum_congr rfl (fun _ _ => UnitaryCart.pairZ_I ..)

theorem kip_pi [Fintype ι] (x y : ∀ i, B i) :
    kip x y = ∑ i, kip (x i) (y i) := by
  ext <;> simp [pairZ_pi, kip_im]

end Pi

variable [Module KC A]

instance {m n : Type} [Finite m] [Finite n] [UnitaryCart A] :
    UnitaryCart (Matrix m n A) :=
  (inferInstance : UnitaryCart (m → n → A))

theorem kip_matrix {m n : Type} [Fintype m] [Fintype n] (x y : Matrix m n A) :
    kip x y = ∑ i, ∑ j, kip (x i j) (y i j) := by
  change kip (A := m → n → A) x y = _
  erw [kip_pi]
  exact Finset.sum_congr rfl (fun _ _ => kip_pi ..)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

instance [UnitaryCart A] [UnitaryCart B] : UnitaryCart (A × B) where
  pairZ_I x y := by simp only [pairZ_prod, Prod.smul_fst, Prod.smul_snd, UnitaryCart.pairZ_I]

theorem kip_prod (x y : A × B) : kip x y = kip x.1 y.1 + kip x.2 y.2 := by
  ext <;> simp [pairZ_prod, kip_im]

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
