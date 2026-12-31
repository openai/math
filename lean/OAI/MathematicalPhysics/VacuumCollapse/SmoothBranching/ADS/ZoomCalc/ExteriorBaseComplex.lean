module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex arithmetic over K, elementary functions, and matrices

* Complexification `KC`, compatible with the shape operations.
* Nonnegative square root in `K`, absolute value in `KC`.
* Trig functions in `K`, phases in `KC`.

We don't need exponentials of large positive real part (which would grow
super-polynomially, hence wouldn't be representable in this framework).
Oscillatory phases, even with large frequency, are fine.

Also, we equip matrix spaces with the shape instances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra
open scoped ComplexConjugate

section Scalar

variable [Zoom]

/-- Complexification. -/
def KC : Type := QuadraticAlgebra K (-1) 0

namespace KC

private local instance : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r => ne_of_gt ((by simp : (-1:K) + 0 * r < 0).trans_le (sq_nonneg r))⟩

@[no_expose] instance : Field KC :=
  inferInstanceAs (Field (QuadraticAlgebra K (-1) 0))

instance : CharZero KC :=
  inferInstanceAs (CharZero (QuadraticAlgebra K (-1) 0))

@[no_expose] instance : Algebra K KC :=
  inferInstanceAs (Algebra K (QuadraticAlgebra K (-1) 0))

@[no_expose] instance : StarRing KC :=
  inferInstanceAs (StarRing (QuadraticAlgebra K (-1) 0))

def mk (re im : K) : KC := ⟨re, im⟩
def re (z : KC) : K := z.1
def im (z : KC) : K := z.2
def I : KC := mk 0 1

@[coe, expose] def ofK (a : K) : KC := algebraMap K KC a
instance : Coe K KC := ⟨ofK⟩

variable (z w : KC) (a b : K) (n : ℕ) (m : ℤ) (q : ℚ)

@[ext] theorem ext {z w : KC} (r : z.re = w.re) (i : z.im = w.im) : z = w :=
  QuadraticAlgebra.ext r i

@[simp] theorem mk_eta : mk z.re z.im = z := Eq.refl _
@[simp] theorem mk_re : (mk a b).re = a := Eq.refl _
@[simp] theorem mk_im : (mk a b).im = b := Eq.refl _
@[simp] theorem ofK_re : (ofK a).re = a := Eq.refl _
@[simp] theorem ofK_im : (ofK a).im = 0 := Eq.refl _
@[simp] theorem zero_re : (0:KC).re = 0 := Eq.refl _
@[simp] theorem zero_im : (0:KC).im = 0 := Eq.refl _
@[simp] theorem one_re : (1:KC).re = 1 := Eq.refl _
@[simp] theorem one_im : (1:KC).im = 0 := Eq.refl _
@[simp] theorem I_re : (I).re = 0 := Eq.refl _
@[simp] theorem I_im : (I).im = 1 := Eq.refl _
@[simp] theorem add_re : (z + w).re = z.re + w.re := Eq.refl _
@[simp] theorem add_im : (z + w).im = z.im + w.im := Eq.refl _
@[simp] theorem neg_re : (-z).re = -z.re := Eq.refl _
@[simp] theorem neg_im : (-z).im = -z.im := Eq.refl _
@[simp] theorem sub_re : (z - w).re = z.re - w.re := Eq.refl _
@[simp] theorem sub_im : (z - w).im = z.im - w.im := Eq.refl _
@[simp] theorem smul_re : (a • z).re = a * z.re := Eq.refl _
@[simp] theorem smul_im : (a • z).im = a * z.im := Eq.refl _
@[simp] theorem natCast_re : (↑n:KC).re = n := Eq.refl _
@[simp] theorem natCast_im : (↑n:KC).im = 0 := Eq.refl _
@[simp] theorem ofNat_re [n.AtLeastTwo] : ((ofNat(n):KC)).re = ofNat(n) := Eq.refl _
@[simp] theorem ofNat_im [n.AtLeastTwo] : ((ofNat(n):KC)).im = 0 := Eq.refl _
@[simp] theorem intCast_re : (↑m:KC).re = m := Eq.refl _
@[simp] theorem intCast_im : (↑m:KC).im = 0 := Eq.refl _
@[simp] theorem ratCast_re : (↑q:KC).re = q := Eq.refl _
@[simp] theorem ratCast_im : (↑q:KC).im = 0 := Eq.refl _

@[simp] theorem mul_re : (z * w).re = z.re * w.re - z.im * w.im := by
  change z.re * w.re + -1 * z.im * w.im = _
  rw [neg_one_mul, neg_mul, ← sub_eq_add_neg]

@[simp] theorem mul_im : (z * w).im = z.re * w.im + z.im * w.re := by
  change z.re * w.im + z.im * w.re + 0 * z.im * w.im = _
  rw [zero_mul, zero_mul, add_zero]

@[simp] theorem conj_re : (conj z).re = z.re := by
  change z.re + 0 * z.im = z.re
  rw [zero_mul, add_zero]

@[simp] theorem conj_im : (conj z).im = -z.im := Eq.refl _

@[simp] theorem star_def : star z = conj z := rfl

theorem ofK_injective : Function.Injective ofK := (algebraMap K KC).injective

@[simp, norm_cast] theorem ofK_inj : ofK a = ofK b ↔ a = b := ofK_injective.eq_iff

@[simp, norm_cast] theorem ofK_zero : ofK 0 = 0 := map_zero (algebraMap K KC)
@[simp, norm_cast] theorem ofK_one : ofK 1 = 1 := map_one (algebraMap K KC)

@[simp] theorem ofK_eq_zero : ofK a = 0 ↔ a = 0 := by rw [← ofK_zero, ofK_inj]
@[simp] theorem ofK_eq_one : ofK a = 1 ↔ a = 1 := by rw [← ofK_one, ofK_inj]

@[simp, norm_cast] theorem ofK_add : ofK (a + b) = ofK a + ofK b :=
  map_add (algebraMap K KC) a b

@[simp, norm_cast] theorem ofK_neg : ofK (-a) = -ofK a :=
  map_neg (algebraMap K KC) a

@[simp, norm_cast] theorem ofK_sub : ofK (a - b) = ofK a - ofK b :=
  map_sub (algebraMap K KC) a b

@[simp, norm_cast] theorem ofK_mul : ofK (a * b) = ofK a * ofK b :=
  map_mul (algebraMap K KC) a b

@[simp, norm_cast] theorem ofK_inv : ofK (a⁻¹) = (ofK a)⁻¹ :=
  map_inv₀ (algebraMap K KC) a

@[simp, norm_cast] theorem ofK_div : ofK (a / b) = ofK a / ofK b :=
  map_div₀ (algebraMap K KC) a b

@[simp, norm_cast] theorem ofK_pow : ofK (a ^ n) = ofK a ^ n :=
  map_pow (algebraMap K KC) a n

@[simp, norm_cast] theorem ofK_zpow : ofK (a ^ m) = ofK a ^ m :=
  map_zpow₀ (algebraMap K KC) a m

@[simp, norm_cast] theorem ofK_natCast : ofK n = n := Eq.refl _
@[simp, norm_cast] theorem ofK_ofNat [n.AtLeastTwo] : ofK ofNat(n) = ofNat(n) := Eq.refl _
@[simp, norm_cast] theorem ofK_intCast : ofK m = m := Eq.refl _
@[simp, norm_cast] theorem ofK_ratCast : ofK q = q := Eq.refl _

@[simp] theorem conj_ofK : conj (ofK a) = a := by ext <;> simp
@[simp] theorem conj_I : conj I = -I := by ext <;> simp
@[simp] theorem I_mul_I : I * I = -1 := by ext <;> simp
@[simp] theorem I_sq : I ^ 2 = -1 := by rw [sq, I_mul_I]
@[simp] theorem I_ne_zero : I ≠ 0 := fun h => one_ne_zero (congrArg im h)

@[simp] theorem re_add_im : ofK z.re + ofK z.im * I = z := by ext <;> simp

@[simp] theorem algebraMap_apply : algebraMap K KC a = a := rfl

theorem smul_def (a : K) (z : KC) : a • z = ofK a * z := Algebra.smul_def _ _

section
variable {ι : Type*} (s : Finset ι) (f : ι → K)

@[norm_cast] theorem ofK_sum : ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K KC) f s

@[norm_cast] theorem ofK_prod : ofK (∏ i ∈ s, f i) = ∏ i ∈ s, ofK (f i) :=
  map_prod (algebraMap K KC) f s
end

@[expose] def reₗ : KC →ₗ[K] K where
  toFun := re
  map_add' := add_re
  map_smul' _ _ := smul_re ..

@[expose] def imₗ : KC →ₗ[K] K where
  toFun := im
  map_add' := add_im
  map_smul' _ _ := smul_im ..

@[simp] theorem reₗ_apply : reₗ z = z.re := rfl
@[simp] theorem imₗ_apply : imₗ z = z.im := rfl

section
variable {ι : Type*} (s : Finset ι) (f : ι → KC)
@[simp] theorem re_sum : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum reₗ f s
@[simp] theorem im_sum : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum imₗ f s
end

def normSq (z : KC) : K := QuadraticAlgebra.norm z

theorem normSq_apply : z.normSq = z.re ^ 2 + z.im ^ 2 := by
  change z.re * z.re + 0 * z.re * z.im - -1 * z.im * z.im = _
  simp only [zero_mul, add_zero, one_mul, neg_mul, sub_neg_eq_add, sq]

theorem mul_conj : z * conj z = z.normSq :=
  (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

theorem inv_def : z⁻¹ = (z.normSq)⁻¹ • conj z := Eq.refl _

@[simp] theorem normSq_zero : normSq 0 = 0 := QuadraticAlgebra.norm_zero
@[simp] theorem normSq_one : normSq 1 = 1 := QuadraticAlgebra.norm_one
@[simp] theorem normSq_I : normSq I = 1 := by simp [normSq_apply]

@[simp] theorem normSq_conj : normSq (conj z) = normSq z := QuadraticAlgebra.norm_star z
@[simp] theorem normSq_neg : normSq (-z) = normSq z := QuadraticAlgebra.norm_neg z

@[simp] theorem normSq_mul : normSq (z * w) = normSq z * normSq w :=
  map_mul QuadraticAlgebra.norm z w

@[simp] theorem normSq_ofK : normSq (ofK a) = a ^ 2 := QuadraticAlgebra.norm_algebraMap _

@[simp] theorem normSq_eq_zero : normSq z = 0 ↔ z = 0 :=
  QuadraticAlgebra.norm_eq_zero_iff_eq_zero

theorem re_sq_le_normSq : z.re ^ 2 ≤ z.normSq := by
  rw [normSq_apply]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem im_sq_le_normSq : z.im ^ 2 ≤ z.normSq := by
  rw [normSq_apply]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem normSq_nonneg : 0 ≤ z.normSq := (sq_nonneg _).trans z.re_sq_le_normSq

theorem normSq_pos {z : KC} (h : z ≠ 0) : 0 < z.normSq :=
  lt_of_le_of_ne' z.normSq_nonneg (mt (normSq_eq_zero z).mp h)

end KC

/-! ## Complex shape -/

instance : StarRing K := starRingOfComm
instance : TrivialStar K := ⟨fun _ => rfl⟩
instance : StarModule K KC where
  star_smul a z := by rw [KC.star_def, star_trivial, KC.star_def, KC.smul_def, map_mul,
    KC.conj_ofK, KC.smul_def]

variable {p q : ℝ} {a b : K} {x y : Hy ℝ} {z w : KC} {u v : Hy ℂ}

instance : Prices KC where
  price p z := Price p z.re ∧ Price p z.im
  mono h g := ⟨h.1.mono g, h.2.mono g⟩
  close h := ⟨Price.close fun _ g => (h _ g).1, Price.close fun _ g => (h _ g).2⟩

theorem price_kc_iff : Price p z ↔ Price p z.re ∧ Price p z.im := Iff.rfl

theorem Price.re (h : Price p z) : Price p z.re := h.1
theorem Price.im (h : Price p z) : Price p z.im := h.2

theorem high_kc_iff : High p z ↔ High p z.re ∧ High p z.im :=
  high_prod_iff (x := (z.re, z.im))

theorem High.re (h : High p z) : High p z.re := (high_kc_iff.mp h).1
theorem High.im (h : High p z) : High p z.im := (high_kc_iff.mp h).2

theorem Price.mk (h : Price p a) (g : Price p b) : Price p (KC.mk a b) := ⟨h,g⟩

instance : Arcs KC where
  arc f := Arc (fun t => (f t).re) ∧ Arc (fun t => (f t).im)
  congr h g := ⟨h.1.congr fun _ ht => congrArg KC.re (g ht),
    h.2.congr fun _ ht => congrArg KC.im (g ht)⟩
  const _ := ⟨.const _,.const _⟩

section
variable {f : K → KC} {r s : K → K}

theorem arc_kc_iff : Arc f ↔ Arc (fun t => (f t).re) ∧ Arc (fun t => (f t).im) := Iff.rfl

theorem Arc.re (h : Arc f) : Arc (fun t => (f t).re) := h.1
theorem Arc.im (h : Arc f) : Arc (fun t => (f t).im) := h.2

theorem Arc.mk (h : Arc r) (g : Arc s) : Arc (fun t => KC.mk (r t) (s t)) := ⟨h,g⟩

theorem Arc.ofK (h : Arc r) : Arc (fun t => KC.ofK (r t)) := ⟨h, .const _⟩
end

instance : Reps KC ℂ where
  Reads z u := Reads z.re u.re ∧ Reads z.im u.im
  exists_reads z := ⟨⟨rep z.re, rep z.im⟩, .rep _, .rep _⟩
  unique h g := KC.ext (h.1.uniq g.1) (h.2.uniq g.2)
  congr h g := ⟨h.1.congr (g.mono (congrArg Complex.re)), h.2.congr (g.mono (congrArg Complex.im))⟩

theorem reads_kc_iff : Reads z u ↔ Reads z.re u.re ∧ Reads z.im u.im := Iff.rfl

theorem Reads.re (h : Reads z u) : Reads z.re u.re := h.1
theorem Reads.im (h : Reads z u) : Reads z.im u.im := h.2

theorem Reads.mk (h : Reads a x) (g : Reads b y) : Reads (KC.mk a b) (Complex.mk x y) := ⟨h,g⟩
theorem Reads.ofK (h : Reads a x) : Reads (KC.ofK a) (Complex.ofReal x) := ⟨h,.zero⟩

instance : Cart KC where
  Index := Bool
  finite := inferInstance
  coord := {
    toFun := fun z i => cond i z.im z.re
    invFun := fun f => KC.mk (f false) (f true)
    left_inv := fun z => z.mk_eta
    right_inv := fun _ => funext (by rintro (_|_); exact KC.mk_re ..; exact KC.mk_im ..)
    map_add' := fun _ _ => funext (by rintro (_|_); exact KC.add_re ..; exact KC.add_im ..)
    map_smul' := fun _ _ => funext (by rintro (_|_); exact KC.smul_re ..; exact KC.smul_im ..)
  }
  price_iff := ⟨by rintro h (_|_); exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩
  arc_iff := ⟨by rintro h (_|_); exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

instance : RepsCart KC ℂ where
  coord := {
    toFun := fun z i => cond i z.im z.re
    invFun := fun f => ⟨f false,f true⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => funext (by rintro (_|_) <;> rfl)
    map_add' := fun _ _ => funext (by rintro (_|_) <;> rfl)
    map_smul' := fun _ _ => funext (by rintro (_|_); exact Complex.smul_re ..; exact Complex.smul_im ..)
  }
  reads_iff := ⟨by rintro h (_|_); exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

-- cache instance paths through Cart

instance : PriceFinite KC := inferInstance
instance : PriceComplete KC := inferInstance
instance : PriceGroup KC := inferInstance
instance : PriceSMul K KC := inferInstance
instance : RepsGroup KC ℂ := inferInstance
instance : RepsSMul K ℝ KC ℂ := inferInstance

instance : PriceOne KC where
  one := ⟨.one,.zero⟩

instance : PriceMul KC where
  mul h g := by
    rw [price_kc_iff, KC.mul_re, KC.mul_im]
    exact ⟨(h.re.mul g.re).sub (h.im.mul g.im), (h.re.mul g.im).add (h.im.mul g.re)⟩

instance : RepsOne KC ℂ where
  one := ⟨.one,.zero⟩

instance : RepsMul KC ℂ where
  mul h g := by
    simp only [reads_kc_iff, KC.mul_re, KC.mul_im, Complex.mul_re, Complex.mul_im]
    exact ⟨(h.re.mul g.re).sub (h.im.mul g.im), (h.re.mul g.im).add (h.im.mul g.re)⟩

theorem Reads.I : Reads KC.I Complex.I := ⟨.zero,.one⟩

theorem Reads.conj (h : Reads z u) : Reads (conj z) (conj u) := by
  simp only [reads_kc_iff, KC.conj_re, KC.conj_im, Complex.conj_re, Complex.conj_im]
  exact ⟨h.re,h.im.neg⟩

theorem Reads.normSq (h : Reads z u) : Reads z.normSq (Complex.normSq u) := by
  simp only [KC.normSq_apply, Complex.normSq_apply, sq]
  exact (h.re.mul h.re).add (h.im.mul h.im)

instance : RepsInv KC ℂ where
  inv h g := by
    simp only [KC.inv_def, KC.smul_def, Complex.inv_def]
    rw [mul_comm]
    exact h.conj.mul (h.normSq.inv (KC.normSq_pos g).ne').ofK

@[simp] theorem price_ofK_iff : Price p (KC.ofK a) ↔ Price p a :=
  ⟨fun h => h.re, fun h => ⟨h, .zero⟩⟩

@[simp] theorem high_ofK_iff : High p (KC.ofK a) ↔ High p a := by simp only [High, price_ofK_iff]
@[simp] theorem low_ofK_iff : Low p (KC.ofK a) ↔ Low p a := not_congr high_ofK_iff

theorem Price.ofK (h : Price p a) : Price p (KC.ofK a) := price_ofK_iff.mpr h

theorem High.ofK (h : High p a) : High p (KC.ofK a) := high_ofK_iff.mpr h

theorem Low.ofK (h : Low p a) : Low p (KC.ofK a) := low_ofK_iff.mpr h

theorem ExactPrice.ofK (h : ExactPrice p a) : ExactPrice p (KC.ofK a) :=
  ⟨h.price.ofK,h.low.ofK⟩

@[simp] theorem price_conj_iff : Price p (conj z) ↔ Price p z := by
  simp only [price_kc_iff, KC.conj_re, KC.conj_im, price_neg_iff]

@[simp] theorem high_conj_iff : High p (conj z) ↔ High p z := by simp only [High, price_conj_iff]
@[simp] theorem low_conj_iff : Low p (conj z) ↔ Low p z := not_congr high_conj_iff

theorem Price.conj (h : Price p z) : Price p (conj z) := price_conj_iff.mpr h

theorem High.conj (h : High p z) : High p (conj z) := high_conj_iff.mpr h

theorem Low.conj (h : Low p z) : Low p (conj z) := low_conj_iff.mpr h

theorem ExactPrice.conj (h : ExactPrice p z) : ExactPrice p (conj z) :=
  ⟨h.price.conj,h.low.conj⟩

theorem Price.I : Price 0 KC.I := ⟨.zero,.one⟩

/-- Embedding of the ordinary complex numbers. -/
def KC.complex : ℂ →+* KC where
  toFun z := mk (K.real z.re) (K.real z.im)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp] theorem KC.complex_re (c : ℂ) : (complex c).re = K.real c.re := Eq.refl _
@[simp] theorem KC.complex_im (c : ℂ) : (complex c).im = K.real c.im := Eq.refl _

@[simp] theorem KC.complex_ofReal (c : ℝ) : complex c = ofK (K.real c) := by ext <;> simp

theorem Reads.complex (c : ℂ) : Reads (KC.complex c) c := ⟨.real _,.real _⟩

theorem Price.complex (c : ℂ) : Price 0 (KC.complex c) := ⟨.real _,.real _⟩

/-! ## Square root -/

theorem Moderate.sqrt (h : Moderate x) : Moderate (Real.sqrt x) := by
  obtain ⟨p,hp⟩ := moderate_iff.mp h
  refine moderate_iff.mpr ⟨p/2, hp.mono fun hp => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (stepR_pos _).le, sq,
    ← stepR_add, add_halves]
  exact (le_abs_self _).trans hp

private theorem lift_sqrt (h : Reads a x) :
    ∃ b : K, Reads b (Real.sqrt x) ∧ 0 ≤ b ∧ b ^ 2 = max a 0 := by
  obtain ⟨b,hb⟩ := h.moderate.sqrt.exists_value
  exact ⟨b, hb, hb.nonneg (.of_forall (Real.sqrt_nonneg _)),
    (hb.pow 2).eq (h.max .zero) (.of_forall Real.sq_sqrt')⟩

namespace K

def sqrt (a : K) : K := (lift_sqrt (.rep a)).choose

theorem sqrt_nonneg (a : K) : 0 ≤ sqrt a :=
  (lift_sqrt (.rep a)).choose_spec.2.1

theorem sq_sqrt' (a : K) : sqrt a ^ 2 = max a 0 :=
  (lift_sqrt (.rep a)).choose_spec.2.2

theorem sq_sqrt (ha : 0 ≤ a) : sqrt a ^ 2 = a := (sq_sqrt' a).trans (max_eq_left ha)

theorem sqrt_eq (hb : 0 ≤ b) (h : b ^ 2 = a) : sqrt a = b := by
  subst a
  exact (sq_eq_sq₀ (sqrt_nonneg _) hb).mp (sq_sqrt (sq_nonneg _))

@[simp] theorem sqrt_zero : sqrt 0 = 0 := sqrt_eq le_rfl (by simp)
@[simp] theorem sqrt_one : sqrt 1 = 1 := sqrt_eq zero_le_one (one_pow _)

theorem sqrt_sq (ha : 0 ≤ a) : sqrt (a ^ 2) = a := sqrt_eq ha rfl
theorem sqrt_sq_eq_abs (a : K) : sqrt (a ^ 2) = |a| := sqrt_eq (abs_nonneg _) (sq_abs _)

theorem sqrt_le_left (hb : 0 ≤ b) : sqrt a ≤ b ↔ a ≤ b ^ 2 := by
  rw [← sq_le_sq₀ (sqrt_nonneg _) hb, sq_sqrt', max_le_iff, and_iff_left (sq_nonneg _)]

theorem sqrt_mono : Monotone sqrt :=
  fun _ _ h => (sqrt_le_left (sqrt_nonneg _)).mpr (by rw [sq_sqrt']; exact h.trans (le_max_left ..))

@[simp] theorem sqrt_pos : 0 < sqrt a ↔ 0 < a := by
  rw [← not_le, sqrt_le_left le_rfl, sq, zero_mul, not_le]

theorem sqrt_nonpos (ha : a ≤ 0) : sqrt a = 0 :=
  ((sqrt_mono ha).trans_eq sqrt_zero).antisymm (sqrt_nonneg _)

theorem sqrt_mul (ha : 0 ≤ a) (b : K) : sqrt (a * b) = sqrt a * sqrt b := by
  rcases le_total 0 b with hb | hb
  · exact sqrt_eq (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (by rw [mul_pow, sq_sqrt ha, sq_sqrt hb])
  · rw [sqrt_nonpos hb, mul_zero]
    exact sqrt_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb)

end K

theorem Reads.sqrt (h : Reads a x) : Reads a.sqrt (Real.sqrt x) := by
  obtain ⟨b,hb,hpos,hsq⟩ := lift_sqrt h
  rwa [(sq_eq_sq₀ a.sqrt_nonneg hpos).mp (a.sq_sqrt'.trans hsq.symm)]

@[simp] theorem K.sqrt_real (c : ℝ) : sqrt (real c) = real (Real.sqrt c) :=
  (Reads.real c).sqrt.uniq (.real _)

@[simp] theorem K.sqrt_mon (p : ℝ) : sqrt (mon p) = mon (p/2) :=
  sqrt_eq (mon_pos _).le (by rw [sq, ← mon_add, add_halves])

theorem Price.sqrt (h : Price p a) : Price (p/2) a.sqrt := by
  refine Price.close fun q hq => Price.of_mon ?_
  rw [abs_of_nonneg a.sqrt_nonneg, K.sqrt_le_left (mon_pos _).le, sq, ← mon_add]
  exact (le_abs_self _).trans (price_mon_all_iff.mp h _ (by linarith)).le

theorem High.sqrt (h : High p a) : High (p/2) a.sqrt :=
  let ⟨_,g,h⟩ := h
  h.sqrt.high (by linarith)

theorem Low.sqrt (h : Low p a) (ha : 0 ≤ a) : Low (p/2) a.sqrt := by
  intro g
  have h' := g.mul g
  rw [add_halves, ← sq, K.sq_sqrt ha] at h'
  exact h h'

theorem ExactPrice.sqrt (h : ExactPrice p a) (ha : 0 ≤ a) : ExactPrice (p/2) a.sqrt :=
  ⟨h.price.sqrt,h.low.sqrt ha⟩

/-! ## Absolute value and complex pricing -/

namespace KC

@[expose] def abs (z : KC) : K := z.normSq.sqrt

theorem abs_nonneg (z : KC) : 0 ≤ z.abs := K.sqrt_nonneg _
theorem sq_abs (z : KC) : z.abs ^ 2 = z.normSq := K.sq_sqrt z.normSq_nonneg

@[simp] theorem abs_eq_zero : z.abs = 0 ↔ z = 0 := by
  rw [← sq_eq_sq₀ z.abs_nonneg le_rfl, sq_abs, sq, zero_mul, normSq_eq_zero]

@[simp] theorem abs_pos : 0 < z.abs ↔ z ≠ 0 :=
  lt_iff_le_and_ne.trans ((and_iff_right z.abs_nonneg).trans (not_congr
    (eq_comm.trans abs_eq_zero)))

@[simp] theorem abs_zero : abs 0 = 0 := abs_eq_zero.mpr rfl
@[simp] theorem abs_one : abs 1 = 1 := by rw [abs, normSq_one, K.sqrt_one]
@[simp] theorem abs_I : abs I = 1 := by rw [abs, normSq_I, K.sqrt_one]
@[simp] theorem abs_conj (z : KC) : abs (conj z) = abs z := by simp [abs]
@[simp] theorem abs_neg (z : KC) : abs (-z) = abs z := by simp [abs]
@[simp] theorem abs_ofK (a : K) : abs (ofK a) = |a| := by rw [abs, normSq_ofK, K.sqrt_sq_eq_abs]

@[simp] theorem abs_mul (z w : KC) : abs (z * w) = abs z * abs w := by
  rw [abs, normSq_mul, K.sqrt_mul z.normSq_nonneg]
  rfl

private def absHom : KC →*₀ K where
  toFun := abs
  map_zero' := abs_zero
  map_one' := abs_one
  map_mul' := abs_mul

@[simp] theorem abs_inv (z : KC) : abs z⁻¹ = (abs z)⁻¹ := map_inv₀ absHom z
@[simp] theorem abs_div (z w : KC) : abs (z / w) = abs z / abs w := map_div₀ absHom z w
@[simp] theorem abs_pow (z : KC) (n : ℕ) : abs (z ^ n) = abs z ^ n := map_pow absHom z n

theorem abs_re_le_abs (z : KC) : |z.re| ≤ z.abs := by
  rw [← sq_le_sq₀ (_root_.abs_nonneg _) z.abs_nonneg, _root_.sq_abs, z.sq_abs]
  exact z.re_sq_le_normSq

theorem abs_im_le_abs (z : KC) : |z.im| ≤ z.abs := by
  rw [← sq_le_sq₀ (_root_.abs_nonneg _) z.abs_nonneg, _root_.sq_abs, z.sq_abs]
  exact z.im_sq_le_normSq

end KC

theorem Reads.norm (h : Reads z u) : Reads z.abs ‖u‖ :=
  h.normSq.sqrt.congr (.of_forall (by intro; rw [Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]))

theorem KC.abs_add_le (z w : KC) : (z + w).abs ≤ z.abs + w.abs :=
  ((Reads.rep z).add (.rep w)).norm.le ((Reads.rep z).norm.add (Reads.rep w).norm)
    (.of_forall (norm_add_le ..))

theorem Price.normSq (h : Price p z) : Price (p+p) z.normSq :=
  price_ofK_iff.mp (by rw [← z.mul_conj]; exact h.mul h.conj)

@[simp] theorem price_norm_iff : Price p z.abs ↔ Price p z := by
  refine ⟨fun h => ⟨h.of_abs_le (z.abs_re_le_abs.trans (le_abs_self _)),
    h.of_abs_le (z.abs_im_le_abs.trans (le_abs_self _))⟩, fun h => ?_⟩
  simpa only [add_self_div_two, KC.abs] using h.normSq.sqrt

@[simp] theorem high_norm_iff : High p z.abs ↔ High p z := by simp only [High, price_norm_iff]
@[simp] theorem low_norm_iff : Low p z.abs ↔ Low p z := not_congr high_norm_iff

theorem Price.norm (h : Price p z) : Price p z.abs := price_norm_iff.mpr h

theorem High.norm (h : High p z) : High p z.abs := high_norm_iff.mpr h

theorem Low.norm (h : Low p z) : Low p z.abs := low_norm_iff.mpr h

theorem ExactPrice.norm (h : ExactPrice p z) : ExactPrice p z.abs :=
  ⟨h.price.norm,h.low.norm⟩

instance : PriceInv KC where
  inv h := price_norm_iff.mp (by rw [KC.abs_inv]; exact h.norm.inv)

theorem High.normSq (h : High p z) : High (p+p) z.normSq :=
  high_ofK_iff.mp (by rw [← z.mul_conj]; exact h.mul h.conj)
theorem Low.normSq (h : Low p z) : Low (p+p) z.normSq :=
  low_ofK_iff.mp (by rw [← z.mul_conj]; exact h.mul h.conj)
theorem ExactPrice.normSq (h : ExactPrice p z) : ExactPrice (p+p) z.normSq :=
  ⟨h.price.normSq,h.low.normSq⟩

theorem ExactPrice.I : ExactPrice 0 KC.I :=
  ⟨Price.I, low_norm_iff.mp (by rw [KC.abs_I]; exact ExactPrice.one.low)⟩

@[simp] theorem KC.abs_complex (c : ℂ) : abs (complex c) = K.real ‖c‖ :=
  (Reads.complex c).norm.uniq (.real _)

theorem ExactPrice.complex {c : ℂ} (h : c ≠ 0) : ExactPrice 0 (KC.complex c) :=
  ⟨Price.complex c, low_norm_iff.mp (by
    rw [KC.abs_complex]
    exact (ExactPrice.real (norm_ne_zero_iff.mpr h)).low)⟩

/-! ## Trig functions -/

@[expose] def K.pi : K := K.real Real.pi
theorem K.pi_pos : 0 < pi := by
  simpa only [pi, map_zero] using K.real_strictMono Real.pi_pos
theorem K.pi_ne_zero : pi ≠ 0 := pi_pos.ne'

theorem Reads.pi_const : Reads K.pi Real.pi := .real _
theorem ExactPrice.pi_const : ExactPrice 0 K.pi := .real Real.pi_ne_zero
theorem Price.pi_const : Price 0 K.pi := .real _

def K.sin (a : K) : K := K.of (Real.sin (rep a))
def K.cos (a : K) : K := K.of (Real.cos (rep a))

private theorem lift_trig (f : ℝ → ℝ) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) (h : Reads a x) :
    Reads (K.of (f (rep a))) (f x) :=
  have m : Moderate (f (rep a)) := moderate_iff.mpr ⟨0, .of_forall
    ((hb _).trans_eq stepR_zero.symm)⟩
  m.reads.of_flat ((reads_iff_flat.mp h).of_bound (.of_abs_le (.of_forall (hl ..))))

theorem Reads.sin (h : Reads a x) : Reads a.sin (Real.sin x) :=
  lift_trig _ Real.abs_sin_le_one Real.abs_sin_sub_sin_le h

theorem Reads.cos (h : Reads a x) : Reads a.cos (Real.cos x) :=
  lift_trig _ Real.abs_cos_le_one Real.abs_cos_sub_cos_le h

namespace K

@[simp] theorem sin_real (c : ℝ) : sin (real c) = real (Real.sin c) :=
  (Reads.real c).sin.uniq (.real _)
@[simp] theorem cos_real (c : ℝ) : cos (real c) = real (Real.cos c) :=
  (Reads.real c).cos.uniq (.real _)

@[simp] theorem sin_zero : sin 0 = 0 := by simpa using sin_real 0
@[simp] theorem cos_zero : cos 0 = 1 := by simpa using cos_real 0

@[simp] theorem sin_pi : sin pi = 0 := by simp [pi]
@[simp] theorem cos_pi : cos pi = -1 := by simp [pi]

@[simp] theorem sin_pi_div_two : sin (pi / 2) = 1 := by
  simpa only [pi, map_div₀, map_ofNat, Real.sin_pi_div_two, map_one] using sin_real (Real.pi / 2)

@[simp] theorem cos_pi_div_two : cos (pi / 2) = 0 := by
  simpa only [pi, map_div₀, map_ofNat, Real.cos_pi_div_two, map_zero] using cos_real (Real.pi / 2)

variable (a b)

@[simp] theorem sin_neg : sin (-a) = -sin a :=
  (Reads.rep a).neg.sin.eq (Reads.rep a).sin.neg (.of_forall (Real.sin_neg _))

@[simp] theorem cos_neg : cos (-a) = cos a :=
  (Reads.rep a).neg.cos.eq (Reads.rep a).cos (.of_forall (Real.cos_neg _))

theorem sin_add : sin (a+b) = sin a * cos b + cos a * sin b :=
  have h := Reads.rep a
  have g := Reads.rep b
  (h.add g).sin.eq ((h.sin.mul g.cos).add (h.cos.mul g.sin)) (.of_forall (Real.sin_add ..))

theorem cos_add : cos (a+b) = cos a * cos b - sin a * sin b :=
  have h := Reads.rep a
  have g := Reads.rep b
  (h.add g).cos.eq ((h.cos.mul g.cos).sub (h.sin.mul g.sin)) (.of_forall (Real.cos_add ..))

@[simp] theorem sin_sq_add_cos_sq : sin a ^ 2 + cos a ^ 2 = 1 :=
  have h := Reads.rep a
  ((h.sin.pow 2).add (h.cos.pow 2)).eq .one (.of_forall (Real.sin_sq_add_cos_sq _))

theorem abs_sin_le_one : |sin a| ≤ 1 :=
  (Reads.rep a).sin.abs.le .one (.of_forall (Real.abs_sin_le_one _))

theorem abs_cos_le_one : |cos a| ≤ 1 :=
  (Reads.rep a).cos.abs.le .one (.of_forall (Real.abs_cos_le_one _))

theorem abs_sin_sub_sin_le : |sin a - sin b| ≤ |a-b| :=
  have h := Reads.rep a
  have g := Reads.rep b
  (h.sin.sub g.sin).abs.le (h.sub g).abs (.of_forall (Real.abs_sin_sub_sin_le ..))

theorem abs_cos_sub_cos_le : |cos a - cos b| ≤ |a-b| :=
  have h := Reads.rep a
  have g := Reads.rep b
  (h.cos.sub g.cos).abs.le (h.sub g).abs (.of_forall (Real.abs_cos_sub_cos_le ..))

end K

theorem Price.sin (a : K) : Price 0 a.sin := Price.of_mon (by rw [mon_zero]; exact a.abs_sin_le_one)
theorem Price.cos (a : K) : Price 0 a.cos := Price.of_mon (by rw [mon_zero]; exact a.abs_cos_le_one)

theorem Price.sin_sub (h : Price p (a-b)) : Price p (a.sin - b.sin) :=
  h.of_abs_le (a.abs_sin_sub_sin_le b)
theorem Price.cos_sub (h : Price p (a-b)) : Price p (a.cos - b.cos) :=
  h.of_abs_le (a.abs_cos_sub_cos_le b)

/-! ## Phases -/

@[expose] def KC.phase (a : K) : KC := mk a.cos a.sin

@[expose] def KC.wave (a : K) : KC := phase (2 * K.pi * a)

theorem Reads.phase (h : Reads a x) : Reads (KC.phase a) (Complex.exp (x * Complex.I)) := by
  simp only [reads_kc_iff, KC.phase, KC.mk_re, KC.mk_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨h.cos,h.sin⟩

theorem Reads.wave (h : Reads a x) : Reads (KC.wave a)
    (Complex.exp (Complex.ofReal (2 * Real.pi * x) * Complex.I)) :=
  (((Reads.ofNat (A:=K) 2).mul .pi_const).mul h).phase

namespace KC

variable (a b)

@[simp] theorem phase_re : (phase a).re = a.cos := mk_re ..
@[simp] theorem phase_im : (phase a).im = a.sin := mk_im ..

theorem phase_add : phase (a+b) = phase a * phase b := by
  ext
  · rw [mul_re, phase_re, phase_re, phase_re, phase_im, phase_im, K.cos_add]
  · rw [mul_im, phase_im, phase_im, phase_im, phase_re, phase_re, K.sin_add, add_comm]

@[simp] theorem phase_zero : phase 0 = 1 := by ext <;> simp
@[simp] theorem phase_pi : phase K.pi = -1 := by ext <;> simp
@[simp] theorem phase_pi_div_two : phase (K.pi/2) = I := by ext <;> simp

theorem phase_real (c : ℝ) : phase (K.real c) = complex (Complex.exp (c * Complex.I)) :=
  (Reads.real c).phase.uniq (.complex _)

@[simp] theorem normSq_phase : (phase a).normSq = 1 := by
  rw [normSq_apply, phase_re, phase_im, add_comm, K.sin_sq_add_cos_sq]

@[simp] theorem abs_phase : (phase a).abs = 1 := by rw [abs, normSq_phase, K.sqrt_one]

@[simp] theorem phase_ne_zero : phase a ≠ 0 := abs_pos.mp (by rw [abs_phase]; exact one_pos)

@[simp] theorem conj_phase : conj (phase a) = phase (-a) := by ext <;> simp

theorem phase_neg : phase (-a) = (phase a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← phase_add, neg_add_cancel, phase_zero])

theorem phase_sub : phase (a-b) = phase a / phase b := by
  rw [sub_eq_add_neg, phase_add, phase_neg, div_eq_mul_inv]

theorem wave_add : wave (a+b) = wave a * wave b := by
  simp only [wave, mul_add, phase_add]

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem normSq_wave : (wave a).normSq = 1 := normSq_phase _
@[simp] theorem abs_wave : (wave a).abs = 1 := abs_phase _
@[simp] theorem wave_ne_zero : wave a ≠ 0 := phase_ne_zero _

@[simp] theorem conj_wave : conj (wave a) = wave (-a) := by simp only [wave, conj_phase, mul_neg]

theorem wave_neg : wave (-a) = (wave a)⁻¹ := by simp only [wave, mul_neg, phase_neg]

theorem wave_sub : wave (a-b) = wave a / wave b := by
  rw [sub_eq_add_neg, wave_add, wave_neg, div_eq_mul_inv]

end KC

theorem Price.phase (a : K) : Price 0 (KC.phase a) := ⟨.cos a,.sin a⟩
theorem Price.wave (a : K) : Price 0 (KC.wave a) := .phase _

theorem ExactPrice.phase (a : K) : ExactPrice 0 (KC.phase a) :=
  ⟨.phase a, low_norm_iff.mp (by rw [KC.abs_phase]; exact ExactPrice.one.low)⟩

theorem ExactPrice.wave (a : K) : ExactPrice 0 (KC.wave a) := .phase _

theorem Price.phase_sub (h : Price p (a-b)) : Price p (KC.phase a - KC.phase b) :=
  ⟨h.cos_sub,h.sin_sub⟩

theorem Price.wave_sub (h : Price p (a-b)) : Price p (KC.wave a - KC.wave b) :=
  Price.phase_sub (by
    rw [← mul_sub]
    simpa only [zero_add] using ((Price.ofNat 2).mul Price.pi_const).mul h)

theorem IntK.wave_eq_one (h : IntK a) : KC.wave a = 1 := by
  obtain ⟨m,hm⟩ := h
  refine hm.wave.eq .one (.of_forall ?_)
  intro
  push_cast
  rw [mul_comm _ (↑m : ℂ), mul_assoc, Complex.exp_int_mul_two_pi_mul_I]

omit [Zoom] in
private theorem wave_lower_raw (t : ℝ) (ht : |t| ≤ 1/2) :
    |t| ≤ ‖Complex.exp (Complex.ofReal (2 * Real.pi * t) * Complex.I) - 1‖ := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  linarith [abs_nonneg t]

theorem KC.wave_lower (ha : |a| ≤ 1/2) : |a| ≤ (wave a - 1).abs := by
  have hh : Reads (1/2:K) (1/2) := Reads.one.div (.ofNat 2) two_ne_zero
  have hc := ((Reads.rep a).max hh.neg).min hh
  rw [max_eq_left (abs_le.mp ha).1, min_eq_left (abs_le.mp ha).2] at hc
  refine hc.abs.le (hc.wave.sub .one).norm (.of_forall (wave_lower_raw _ (abs_le.mpr ?_)))
  exact ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩

theorem Low.wave_sub_one (h : Low p a) (ha : |a| ≤ 1/2) : Low p (KC.wave a - 1) :=
  low_norm_iff.mp (h.of_abs_le ((KC.wave_lower ha).trans (le_abs_self _)))

theorem IntK.exists_nearest (a : K) : ∃ z, IntK z ∧ |a-z| ≤ 1/2 := by
  obtain ⟨z,hz,h,g⟩ := IntK.exists_floor (a+1/2)
  exact ⟨z,hz,abs_le.mpr ⟨by linarith, by linarith⟩⟩

namespace KC

theorem wave_add_int (a : K) {b : K} (hb : IntK b) : wave (a+b) = wave a := by
  rw [wave_add, hb.wave_eq_one, mul_one]

theorem wave_sub_int (a : K) {b : K} (hb : IntK b) : wave (a-b) = wave a := by
  rw [wave_sub, hb.wave_eq_one, div_one]

theorem wave_eq_one_iff : wave a = 1 ↔ IntK a := by
  refine ⟨fun ha => ?_, IntK.wave_eq_one⟩
  obtain ⟨z,hz,h⟩ := IntK.exists_nearest a
  have h' := wave_lower h
  rw [wave_sub_int _ hz, ha, sub_self, abs_zero] at h'
  rwa [sub_eq_zero.mp (abs_nonpos_iff.mp h')]

theorem wave_eq_wave_iff : wave a = wave b ↔ IntK (a-b) := by
  rw [← wave_eq_one_iff, wave_sub, div_eq_one_iff_eq (wave_ne_zero _)]

@[simp] theorem wave_one : wave 1 = 1 := IntK.one.wave_eq_one

end KC

/-! ## Right-half-plane square root

Only used with `0 < z.re`.
-/

namespace KC

@[expose] def sqrt (z : KC) : KC :=
  let a := K.sqrt ((z.abs + z.re) / 2)
  mk a (z.im / (2 * a))

theorem sqrt_re (z : KC) : z.sqrt.re = K.sqrt ((z.abs + z.re) / 2) := mk_re ..
theorem sqrt_im (z : KC) : z.sqrt.im = z.im / (2 * z.sqrt.re) := mk_im ..

theorem sqrt_re_pos (h : 0 < z.re) : 0 < z.sqrt.re :=
  K.sqrt_pos.mpr (half_pos (add_pos_of_nonneg_of_pos z.abs_nonneg h))

theorem sq_sqrt (h : 0 < z.re) : z.sqrt ^ 2 = z := by
  have ha : 0 < (z.abs + z.re) / 2 := half_pos (add_pos_of_nonneg_of_pos z.abs_nonneg h)
  have hb : z.sqrt.re ^ 2 = (z.abs + z.re) / 2 := K.sq_sqrt ha.le
  have hc := sqrt_re_pos h
  have hd : z.abs ^ 2 = z.re ^ 2 + z.im ^ 2 := z.sq_abs.trans z.normSq_apply
  have he : z.sqrt.im ^ 2 = (z.abs - z.re) / 2 := by
    rw [sqrt_im, div_pow, div_eq_iff (by positivity), mul_pow, hb]
    linarith only [hd]
  rw [sq]
  ext
  · rw [mul_re, ← sq, ← sq, hb, he]; ring
  · rw [mul_im, mul_comm z.sqrt.im, ← two_mul, ← mul_assoc, sqrt_im]
    exact mul_div_cancel₀ _ (by positivity)

theorem sqrt_eq (h : 0 < z.re) (hw : 0 < w.re) (hww : w ^ 2 = z) : z.sqrt = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_sqrt h).trans hww.symm) with e | e
  · exact e
  · have hp := sqrt_re_pos h
    rw [e, neg_re] at hp
    exact (not_lt_of_ge hw.le (neg_pos.mp hp)).elim

theorem sqrt_ofK (h : 0 < a) : sqrt (ofK a) = a.sqrt :=
  sqrt_eq h (K.sqrt_pos.mpr h) (by rw [← ofK_pow, K.sq_sqrt h.le])

theorem sqrt_ne_zero (h : 0 < z.re) : z.sqrt ≠ 0 :=
  fun e => (sqrt_re_pos h).ne' (congrArg re e)

theorem abs_sqrt (h : 0 < z.re) : z.sqrt.abs = K.sqrt z.abs :=
  (K.sqrt_eq z.sqrt.abs_nonneg (by rw [← abs_pow, sq_sqrt h])).symm

end KC

theorem Price.csqrt (g : Price p z) (h : 0 < z.re) : Price (p/2) z.sqrt :=
  price_norm_iff.mp (by rw [KC.abs_sqrt h]; exact g.norm.sqrt)

theorem Low.csqrt (g : Low p z) (h : 0 < z.re) : Low (p/2) z.sqrt :=
  low_norm_iff.mp (by rw [KC.abs_sqrt h]; exact g.norm.sqrt z.abs_nonneg)

/-- Raw formula matching the square root for positive real part. -/
@[expose] def Render.csqrt (z : ℂ) : ℂ :=
  let a := Real.sqrt ((‖z‖ + z.re) / 2)
  ⟨a, z.im / (2 * a)⟩

theorem Reads.csqrt (h : Reads z u) (hz : 0 < z.re) : Reads z.sqrt (Render.csqrt u) :=
  have ha := ((h.norm.add h.re).div (.ofNat 2) two_ne_zero).sqrt
  have hp : 0 < 2 * z.sqrt.re := mul_pos zero_lt_two (KC.sqrt_re_pos hz)
  ha.mk (h.im.div ((Reads.ofNat (A:=K) 2).mul ha) hp.ne')

end Scalar

/-! ## Matrices -/

variable {l m n A R : Type} {p q : ℝ} {X : Matrix m n A}

section Price
variable [Prices A]

instance : Prices (Matrix m n A) :=
  (inferInstance : Prices (m → n → A))

theorem price_matrix_iff : Price p X ↔ ∀ i j, Price p (X i j) := Iff.rfl

theorem Price.entry (h : Price p X) (i j) : Price p (X i j) := h i j

theorem High.entry (h : High p X) (i j) : High p (X i j) :=
  let ⟨_,hq,h⟩ := h
  (h i j).high hq

set_option backward.isDefEq.respectTransparency.types false in
theorem high_matrix_iff [Finite m] [Finite n] : High p X ↔ ∀ i j, High p (X i j) := by
  change High p (show m → n → A from X) ↔ _
  simp only [high_pi_iff]

instance [Finite m] [Finite n] [PriceFinite A] : PriceFinite (Matrix m n A) :=
  (inferInstance : PriceFinite (m → n → A))

instance [AddCommGroup A] [PriceGroup A] : PriceGroup (Matrix m n A) :=
  (inferInstance : PriceGroup (m → n → A))

instance [AddCommGroup A] [PriceGroup A] [PriceComplete A] :
    PriceComplete (Matrix m n A) :=
  (inferInstance : PriceComplete (m → n → A))

instance {B : Type} [Prices B] [SMul B A] [PriceSMul B A] :
    PriceSMul B (Matrix m n A) :=
  (inferInstance : PriceSMul B (m → n → A))

instance [DecidableEq n] [AddCommGroup A] [PriceGroup A] [One A] [PriceOne A] :
    PriceOne (Matrix n n A) where
  one i j := by
    rw [Matrix.one_apply]
    split
    · exact .one
    · exact .zero

variable [Fintype m] [Ring A] [PriceGroup A] [PriceMul A]

theorem Price.matMul {Y : Matrix l m A} (h : Price p Y) (g : Price q X) : Price (p+q) (Y * X) :=
  fun i j => by
    rw [Matrix.mul_apply]
    exact Price.sum (fun k _ => (h i k).mul (g k j))

instance : PriceMul (Matrix m m A) := ⟨Price.matMul⟩

theorem Price.mulVec {Y : Matrix l m A} {x : m → A} (h : Price p Y) (g : Price q x) :
    Price (p+q) (Y.mulVec x) :=
  fun i => Price.sum (fun k _ => (h i k).mul (g k))

end Price

section Arc
variable [Zoom] [Arcs A] {f : K → Matrix m n A}

instance : Arcs (Matrix m n A) :=
  (inferInstance : Arcs (m → n → A))

theorem arc_matrix_iff : Arc f ↔ ∀ i j, Arc (fun t => f t i j) := Iff.rfl

theorem Arc.entry (h : Arc f) (i j) : Arc (fun t => f t i j) := h i j

end Arc

section Reps
variable [Reps A R] {U : Hy (Matrix m n R)}

instance : Reps (Matrix m n A) (Matrix m n R) :=
  (inferInstance : Reps (m → n → A) (m → n → R))

theorem reads_matrix_iff : Reads X U ↔ ∀ i j, Reads (X i j) (U i j) := Iff.rfl

theorem Reads.entry (h : Reads X U) (i j) : Reads (X i j) (U i j) := h i j

instance [AddCommGroup A] [AddCommGroup R] [RepsGroup A R] :
    RepsGroup (Matrix m n A) (Matrix m n R) :=
  (inferInstance : RepsGroup (m → n → A) (m → n → R))

instance {B S : Type} [Reps B S] [SMul B A] [SMul S R] [RepsSMul B S A R] :
    RepsSMul B S (Matrix m n A) (Matrix m n R) :=
  (inferInstance : RepsSMul B S (m → n → A) (m → n → R))

variable [Ring A] [Ring R] [RepsGroup A R]

instance [DecidableEq n] [RepsOne A R] : RepsOne (Matrix n n A) (Matrix n n R) where
  one i j := by
    by_cases h : i = j
    · simpa only [Matrix.one_apply, ite_eq_left h] using (Reads.one (A:=A))
    · simpa only [Matrix.one_apply, ite_eq_right h] using (Reads.zero (A:=A))

variable [Fintype m] [RepsMul A R]

theorem Reads.matMul {Y : Matrix l m A} {V : Hy (Matrix l m R)}
    (h : Reads Y V) (g : Reads X U) : Reads (Y * X) (V * U) :=
  fun i j => by
    simp only [Matrix.mul_apply]
    exact Reads.sum (fun k _ => (h i k).mul (g k j))

instance : RepsMul (Matrix m m A) (Matrix m m R) := ⟨Reads.matMul⟩

theorem Reads.mulVec {Y : Matrix l m A} {V : Hy (Matrix l m R)} {x : m → A} {u : Hy (m → R)}
    (h : Reads Y V) (g : Reads x u) : Reads (Y.mulVec x) (V.mulVec u) :=
  fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Reads.sum (fun k _ => (h i k).mul (g k))

end Reps

variable [Zoom] [Finite m] [Finite n]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

instance : Cart (Matrix m n A) := (inferInstance : Cart (m → n → A))

instance [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] :
    RepsCart (Matrix m n A) (Matrix m n R) :=
  (inferInstance : RepsCart (m → n → A) (m → n → R))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
