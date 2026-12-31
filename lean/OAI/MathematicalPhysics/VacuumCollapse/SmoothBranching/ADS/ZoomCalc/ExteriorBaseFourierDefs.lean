module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand

/-!
# Fourier series and transforms over K

Definitions and unconditional algebra. All three transforms:

* `fourierZ`: Fourier transform (unitary convention) on Cartesian space;
* `fourierCoeffZ`: Fourier coefficients on the unit cube;
* `synthZ`: synthesis from a Fourier series;

are everywhere-defined linear operations, since the integrals have been
extended linearly. For their analysis, see `FourierTheory`; good inputs
are respectively

* liftable functions of bounded support,
* periodic liftable functions,
* functions liftable and of bounded support on the lattice.

The dual space is identified using `pairZ`, the dot product in coordinates.
Values can be in any Cartesian space with compatible complex multiplication.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
public section
noncomputable section

open scoped ComplexConjugate

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section Definitions

/-- Bounded support on the lattice. -/
@[expose] def GridSupportZ {B : Type} [Zero B] (g : A → B) : Prop :=
  ∃ p, ∀ k, CartInt k → g k ≠ 0 → Price p k

variable (A) in
/-- Fourier normalization `(2π)^(-dim(A)/2)`. -/
@[expose] def fourierScale : K :=
  (K.sqrt (2 * K.pi))⁻¹ ^ Nat.card (Cart.Index A)

/-- `exp(2πi ⟨k,x⟩)`. -/
@[expose] def waveZ (k x : A) : KC :=
  KC.wave (pairZ k x)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Periodize over the unit lattice. -/
def periodizeZ (f : A → B) (x : A) : B :=
  ∫ᶻ k, f (x + k) ∂gridZ

theorem periodizeZ_apply (f : A → B) (x : A) :
    periodizeZ f x = ∫ᶻ k, f (x + k) ∂gridZ := Eq.refl _

variable [Module KC B]

/-- Fourier transform (unitary convention). -/
def fourierZ (f : A → B) (ξ : A) : B :=
  fourierScale A • ∫ᶻ x, KC.phase (-pairZ ξ x) • f x

/-- Inverse Fourier transform. -/
@[expose] def fourierInvZ (f : A → B) (x : A) : B :=
  fourierZ f (-x)

/-- Unit-cube Fourier coefficient at `k`. Defined even off the lattice. -/
def fourierCoeffZ (f : A → B) (k : A) : B :=
  ∫ᶻ x, waveZ (-k) x • f x ∂unitZ

/-- Synthesis (the values of `g` off the lattice are ignored). -/
def synthZ (g : A → B) (x : A) : B :=
  ∫ᶻ k, waveZ k x • g k ∂gridZ

theorem fourierZ_apply (f : A → B) (ξ : A) :
    fourierZ f ξ = fourierScale A • ∫ᶻ x, KC.phase (-pairZ ξ x) • f x := Eq.refl _

theorem fourierInvZ_apply (f : A → B) (x : A) :
    fourierInvZ f x = fourierScale A • ∫ᶻ ξ, KC.phase (pairZ x ξ) • f ξ := by
  simp only [fourierInvZ, fourierZ_apply, pairZ_neg_left, neg_neg]

theorem fourierCoeffZ_apply (f : A → B) (k : A) :
    fourierCoeffZ f k = ∫ᶻ x, waveZ (-k) x • f x ∂unitZ := Eq.refl _

theorem synthZ_apply (g : A → B) (x : A) :
    synthZ g x = ∫ᶻ k, waveZ k x • g k ∂gridZ := Eq.refl _

end Definitions

section Scale
variable (A)

theorem fourierScale_pos :
    0 < fourierScale A :=
  pow_pos (inv_pos.mpr <| K.sqrt_pos.mpr <| mul_pos zero_lt_two K.pi_pos) _

theorem fourierScale_sq :
    fourierScale A ^ 2 = (2 * K.pi)⁻¹ ^ Nat.card (Cart.Index A) := by
  have hτ := mul_pos zero_lt_two K.pi_pos
  rw [fourierScale, pow_right_comm, inv_pow, K.sq_sqrt hτ.le]

theorem fourierScale_real :
    fourierScale A = K.real ((Real.sqrt (2 * Real.pi))⁻¹ ^ Nat.card (Cart.Index A)) := by
  rw [map_pow, map_inv₀, ← K.sqrt_real, map_mul, map_ofNat]
  rfl

theorem ExactPrice.fourierScale :
    ExactPrice 0 (fourierScale A) := by
  rw [fourierScale_real]
  exact ExactPrice.real (by positivity)

theorem fourierScale_prod (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] :
    fourierScale (A × B) = fourierScale A * fourierScale B := by
  have h : Nat.card (Cart.Index (A × B)) = Nat.card (Cart.Index A) + Nat.card (Cart.Index B) :=
    Nat.card_sum
  rw [fourierScale, h, pow_add]
  rfl

end Scale

section Wave

theorem pairZ_unit_left (i : Cart.Index A) (x : A) :
    pairZ (Cart.unit i) x = Cart.coord x i := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  rw [pairZ_eq, Cart.coord_unit]
  simp [Pi.single_apply]

theorem pairZ_unit_right (x : A) (i : Cart.Index A) :
    pairZ x (Cart.unit i) = Cart.coord x i := by
  rw [pairZ_comm, pairZ_unit_left]

theorem pairZ_kc (x y : KC) : pairZ x y = x.re * y.re + x.im * y.im := by
  let : Fintype (Cart.Index KC) := inferInstanceAs (Fintype Bool)
  rw [pairZ_eq]
  change (∑ i : Bool, cond i x.im x.re * cond i y.im y.re) = _
  rw [Fintype.sum_bool, add_comm]
  rfl

variable (k l x y : A)

theorem waveZ_comm : waveZ k x = waveZ x k :=
  congrArg KC.wave (pairZ_comm k x)

@[simp] theorem conj_waveZ : conj (waveZ k x) = waveZ (-k) x := by
  simp only [waveZ, KC.conj_wave, pairZ_neg_left]

@[simp] theorem abs_waveZ : (waveZ k x).abs = 1 := KC.abs_wave _
@[simp] theorem normSq_waveZ : (waveZ k x).normSq = 1 := KC.normSq_wave _
@[simp] theorem waveZ_ne_zero : waveZ k x ≠ 0 := KC.wave_ne_zero _
theorem ExactPrice.waveZ : ExactPrice 0 (waveZ k x) := .wave _
theorem Price.waveZ : Price 0 (waveZ k x) := .wave _

@[simp] theorem waveZ_zero_left : waveZ 0 x = 1 := by
  simp only [waveZ, pairZ_zero_left, KC.wave_zero]

@[simp] theorem waveZ_zero_right : waveZ k 0 = 1 := by
  simp only [waveZ, pairZ_zero_right, KC.wave_zero]

theorem waveZ_add_left : waveZ (k + l) x = waveZ k x * waveZ l x := by
  simp only [waveZ, pairZ_add_left, KC.wave_add]

theorem waveZ_add_right : waveZ k (x + y) = waveZ k x * waveZ k y := by
  simp only [waveZ, pairZ_add_right, KC.wave_add]

theorem waveZ_sub_left : waveZ (k - l) x = waveZ k x / waveZ l x := by
  simp only [waveZ, pairZ_sub_left, KC.wave_sub]

theorem waveZ_sub_right : waveZ k (x - y) = waveZ k x / waveZ k y := by
  simp only [waveZ, pairZ_sub_right, KC.wave_sub]

theorem waveZ_neg_left : waveZ (-k) x = (waveZ k x)⁻¹ := by
  simp only [waveZ, pairZ_neg_left, KC.wave_neg]

theorem waveZ_neg_right : waveZ k (-x) = (waveZ k x)⁻¹ := by
  simp only [waveZ, pairZ_neg_right, KC.wave_neg]

theorem waveZ_prod {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (k x : A × B) : waveZ k x = waveZ k.1 x.1 * waveZ k.2 x.2 := by
  simp only [waveZ, pairZ_prod, KC.wave_add]

variable {k x}

theorem exists_waveZ_neg_one (hk : k ≠ 0) : ∃ x, waveZ k x = -1 := by
  have hn := mt pairZ_self_eq_zero.mp hk
  refine ⟨((1 / 2 : K) / pairZ k k) • k, ?_⟩
  rw [waveZ, pairZ_smul_right, div_mul_cancel₀ _ hn, KC.wave]
  rw [show 2 * K.pi * (1 / 2) = K.pi by ring, KC.phase_pi]

theorem CartInt.pairZ (hk : CartInt k) (hx : CartInt x) : IntK (pairZ k x) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [pairZ_eq]
  exact Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero fun i _ => (hk i).mul (hx i)

theorem CartInt.waveZ_eq_one (hk : CartInt k) (hx : CartInt x) : waveZ k x = 1 :=
  (hk.pairZ hx).wave_eq_one

theorem periodicZ_waveZ (hk : CartInt k) : PeriodicZ (waveZ k) := by
  intro x y hy
  rw [waveZ_add_right, hk.waveZ_eq_one hy, mul_one]

end Wave

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

/-! ## Characters, modulation and periodicity -/

theorem fourierZ_modulate (f : A → B) (η ξ : A) :
    fourierZ (fun x => KC.phase (pairZ η x) • f x) ξ = fourierZ f (ξ - η) := by
  simp only [fourierZ_apply, sub_eq_add_neg, pairZ_add_left, pairZ_neg_left, neg_add, neg_neg,
    KC.phase_add, mul_smul]

theorem fourierCoeffZ_modulate (f : A → B) (l k : A) :
    fourierCoeffZ (fun x => waveZ l x • f x) k = fourierCoeffZ f (k - l) := by
  simp only [fourierCoeffZ_apply, sub_eq_add_neg, neg_add, neg_neg, waveZ_add_left, mul_smul]

theorem synthZ_modulate (g : A → B) (y x : A) :
    synthZ (fun k => waveZ k y • g k) x = synthZ g (x + y) := by
  simp only [synthZ_apply, waveZ_add_right, mul_smul]

theorem periodicZ_synthZ (g : A → B) : PeriodicZ (synthZ g) := by
  intro x y hy
  apply integralZ_congr
  intro k hk
  simp only [periodicZ_waveZ hk x y hy]

theorem synthZ_congr {f g : A → B} (h : ∀ k, CartInt k → f k = g k) : synthZ f = synthZ g := by
  funext x
  apply integralZ_congr
  intro k hk
  simp only [h k hk]

theorem fourierCoeffZ_zero_index (f : A → B) :
    fourierCoeffZ f 0 = ∫ᶻ x, f x ∂unitZ := by simp [fourierCoeffZ_apply]

theorem fourierZ_zero_index (f : A → B) :
    fourierZ f 0 = fourierScale A • ∫ᶻ x, f x := by simp [fourierZ_apply]

theorem synthZ_zero_index (g : A → B) :
    synthZ g 0 = ∫ᶻ k, g k ∂gridZ := by simp [synthZ_apply]

/-! ## Linearity -/

theorem fourierZ_add (f g : A → B) (x : A) :
    fourierZ (fun y => f y + g y) x = fourierZ f x + fourierZ g x := by
  simp only [fourierZ_apply, smul_add, integralZ_add]

theorem fourierZ_sub (f g : A → B) (x : A) :
    fourierZ (fun y => f y - g y) x = fourierZ f x - fourierZ g x := by
  simp only [fourierZ_apply, smul_sub, integralZ_sub]

theorem fourierZ_neg (f : A → B) (x : A) :
    fourierZ (fun y => -f y) x = -fourierZ f x := by
  simp only [fourierZ_apply, smul_neg, integralZ_neg]

theorem fourierZ_zero (x : A) :
    fourierZ (fun _ => (0 : B)) x = 0 := by
  simp only [fourierZ_apply, smul_zero, integralZ_zero]

theorem fourierCoeffZ_add (f g : A → B) (x : A) :
    fourierCoeffZ (fun y => f y + g y) x = fourierCoeffZ f x + fourierCoeffZ g x := by
  simp only [fourierCoeffZ_apply, smul_add, integralZ_add]

theorem fourierCoeffZ_sub (f g : A → B) (x : A) :
    fourierCoeffZ (fun y => f y - g y) x = fourierCoeffZ f x - fourierCoeffZ g x := by
  simp only [fourierCoeffZ_apply, smul_sub, integralZ_sub]

theorem fourierCoeffZ_neg (f : A → B) (x : A) :
    fourierCoeffZ (fun y => -f y) x = -fourierCoeffZ f x := by
  simp only [fourierCoeffZ_apply, smul_neg, integralZ_neg]

theorem fourierCoeffZ_zero (x : A) :
    fourierCoeffZ (fun _ => (0 : B)) x = 0 := by
  simp only [fourierCoeffZ_apply, smul_zero, integralZ_zero]

theorem synthZ_add (f g : A → B) (x : A) :
    synthZ (fun y => f y + g y) x = synthZ f x + synthZ g x := by
  simp only [synthZ_apply, smul_add, integralZ_add]

theorem synthZ_sub (f g : A → B) (x : A) :
    synthZ (fun y => f y - g y) x = synthZ f x - synthZ g x := by
  simp only [synthZ_apply, smul_sub, integralZ_sub]

theorem synthZ_neg (f : A → B) (x : A) :
    synthZ (fun y => -f y) x = -synthZ f x := by
  simp only [synthZ_apply, smul_neg, integralZ_neg]

theorem synthZ_zero (x : A) :
    synthZ (fun _ => (0 : B)) x = 0 := by
  simp only [synthZ_apply, smul_zero, integralZ_zero]

variable [IsScalarTower K KC B]

section Naturality

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Module KC C] [IsScalarTower K KC C]

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] in
private theorem map_integralZ_wave (L : B →ₗ[KC] C) (μ : MeasureZ A) (f : A → B) (w : A → KC) :
    L (∫ᶻ x, w x • f x ∂μ) = ∫ᶻ x, w x • L (f x) ∂μ := by
  simpa only [LinearMap.restrictScalars_apply, map_smul] using
    map_integralZ μ (fun x => w x • f x) (L.restrictScalars K)

theorem map_fourierZ (L : B →ₗ[KC] C) (f : A → B) (x : A) :
    L (fourierZ f x) = fourierZ (fun y => L (f y)) x := by
  rw [fourierZ_apply, fourierZ_apply, LinearMap.map_smul_of_tower, map_integralZ_wave]

theorem map_fourierCoeffZ (L : B →ₗ[KC] C) (f : A → B) (x : A) :
    L (fourierCoeffZ f x) = fourierCoeffZ (fun y => L (f y)) x := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply, map_integralZ_wave]

theorem map_synthZ (L : B →ₗ[KC] C) (f : A → B) (x : A) :
    L (synthZ f x) = synthZ (fun y => L (f y)) x := by
  rw [synthZ_apply, synthZ_apply, map_integralZ_wave]

end Naturality

theorem fourierZ_smul (z : KC) (f : A → B) (x : A) :
    fourierZ (fun y => z • f y) x = z • fourierZ f x :=
  (map_fourierZ (z • (LinearMap.id : B →ₗ[KC] B)) f x).symm

theorem fourierZ_smul_k (z : K) (f : A → B) (x : A) :
    fourierZ (fun y => z • f y) x = z • fourierZ f x := by
  simpa only [IsScalarTower.algebraMap_smul] using fourierZ_smul (algebraMap K KC z) f x

theorem fourierCoeffZ_smul (z : KC) (f : A → B) (x : A) :
    fourierCoeffZ (fun y => z • f y) x = z • fourierCoeffZ f x :=
  (map_fourierCoeffZ (z • (LinearMap.id : B →ₗ[KC] B)) f x).symm

theorem fourierCoeffZ_smul_k (z : K) (f : A → B) (x : A) :
    fourierCoeffZ (fun y => z • f y) x = z • fourierCoeffZ f x := by
  simpa only [IsScalarTower.algebraMap_smul] using fourierCoeffZ_smul (algebraMap K KC z) f x

theorem synthZ_smul (z : KC) (f : A → B) (x : A) :
    synthZ (fun y => z • f y) x = z • synthZ f x :=
  (map_synthZ (z • (LinearMap.id : B →ₗ[KC] B)) f x).symm

theorem synthZ_smul_k (z : K) (f : A → B) (x : A) :
    synthZ (fun y => z • f y) x = z • synthZ f x := by
  simpa only [IsScalarTower.algebraMap_smul] using synthZ_smul (algebraMap K KC z) f x

/-- `fourierZ` as a linear map. -/
@[expose] def fourierZLinear : (A → B) →ₗ[KC] (A → B) where
  toFun := fourierZ
  map_add' f g := funext (fourierZ_add f g)
  map_smul' z f := funext (fourierZ_smul z f)

@[simp] theorem fourierZLinear_apply (f : A → B) :
    fourierZLinear f = fourierZ f := rfl

/-- `fourierCoeffZ` as a linear map. -/
@[expose] def fourierCoeffZLinear : (A → B) →ₗ[KC] (A → B) where
  toFun := fourierCoeffZ
  map_add' f g := funext (fourierCoeffZ_add f g)
  map_smul' z f := funext (fourierCoeffZ_smul z f)

@[simp] theorem fourierCoeffZLinear_apply (f : A → B) :
    fourierCoeffZLinear f = fourierCoeffZ f := rfl

/-- `synthZ` as a linear map. -/
@[expose] def synthZLinear : (A → B) →ₗ[KC] (A → B) where
  toFun := synthZ
  map_add' f g := funext (synthZ_add f g)
  map_smul' z f := funext (synthZ_smul z f)

@[simp] theorem synthZLinear_apply (f : A → B) :
    synthZLinear f = synthZ f := rfl

private theorem conj_integralZ_auxFFT {α : Type} (μ : MeasureZ α) (f : α → KC) :
    conj (∫ᶻ x, f x ∂μ) = ∫ᶻ x, conj (f x) ∂μ :=
  map_integralZ μ f (starLinearEquiv K (A := KC)).toLinearMap

theorem conj_fourierZ (f : A → KC) (ξ : A) :
    conj (fourierZ f ξ) = fourierZ (fun x => conj (f x)) (-ξ) := by
  simp only [fourierZ_apply, KC.smul_def, map_mul, KC.conj_ofK,
    conj_integralZ_auxFFT, smul_eq_mul, KC.conj_phase, pairZ_neg_left]

theorem conj_fourierCoeffZ (f : A → KC) (k : A) :
    conj (fourierCoeffZ f k) = fourierCoeffZ (fun x => conj (f x)) (-k) := by
  simp only [fourierCoeffZ_apply, conj_integralZ_auxFFT, smul_eq_mul, map_mul, conj_waveZ]

theorem conj_synthZ (g : A → KC) (x : A) :
    conj (synthZ g x) = synthZ (fun k => conj (g k)) (-x) := by
  simp only [synthZ_apply, conj_integralZ_auxFFT, smul_eq_mul, map_mul, conj_waveZ, waveZ_neg_left,
    waveZ_neg_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
