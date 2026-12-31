module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Phase space: Wigner and short-time Fourier transforms

Rules for phase-space computations on `SoftZ` in the ADS proof.
In particular exact identities here underlie the Wigner arguments, carried out over `K`.

Inputs can take values in a unitary space (e.g., helicities);
Wigner `kwig` then adds over components. It is linear in the first input,
antilinear in the second, total mass `kip2`. Weyl shifts are the operators
`exp(-i Q)` of linear observables `psPair v`, with `Q` (`weylGen`) self-adjoint.
`kwin` is the short-time Fourier transform, the L² pairing of a shifted window
against the signal. Wigner and STFT are related both by parity and by a
symplectic Fourier transform.

* Elementary algebra.
* Linear coordinate changes between different shapes.
* Preservation of bandwidth by Weyl shifts and generators.
* Contract `PhaseTheory`: characterization of Wigner by kernel, transport
  (symplectic covariance), Moyal identities, tensor operations, parameters,
  Bopp formulas etc.
* Corollaries such as `SoftZ.overlap_kwig`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped FastAdd

section
namespace Pack
open ZoomCalc
open scoped ComplexConjugate

/-! ## Weyl shifts -/

section

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module KC B]

theorem weylShift_add (v : A × A) (x y : A → B) :
    weylShift v (x + y) = weylShift v x + weylShift v y :=
  funext fun _ => smul_add ..

theorem weylShift_smul (v : A × A) (c : KC) (x : A → B) :
    weylShift v (c • x) = c • weylShift v x :=
  funext fun _ => smul_comm ..

theorem weylShift_real [Module K B] [IsScalarTower K KC B]
    (v : A × A) (c : K) (x : A → B) :
    weylShift v (c • x) = c • weylShift v x :=
  funext fun _ => smul_comm ..

/-- Weyl shift as a linear map. -/
@[expose] def weylShiftLinear (v : A × A) : (A → B) →ₗ[KC] (A → B) where
  toFun := weylShift v
  map_add' := weylShift_add v
  map_smul' := weylShift_smul v

@[simp] theorem weylShiftLinear_apply (v : A × A) (x : A → B) :
    weylShiftLinear v x = weylShift v x := rfl

@[simp] theorem weylShift_zero (v : A × A) : weylShift v (0 : A → B) = 0 :=
  map_zero (weylShiftLinear v)

@[simp] theorem weylShift_neg (v : A × A) (x : A → B) :
    weylShift v (-x) = -weylShift v x :=
  map_neg (weylShiftLinear v) x

theorem weylShift_sub (v : A × A) (x y : A → B) :
    weylShift v (x - y) = weylShift v x - weylShift v y :=
  map_sub (weylShiftLinear v) x y

theorem weylShift_translate (q : A) (x : A → B) :
    weylShift (q,0) x = fun r => x (r - q) := by
  funext
  simp [weylShift]

theorem weylShift_modulate (p : A) (x : A → B) :
    weylShift (0,p) x = fun q => KC.phase (pairZ p q) • x q := by
  funext
  simp [weylShift]

@[simp] theorem weylShift_zero_left (x : A → B) : weylShift 0 x = x := by
  funext
  simp [weylShift]

theorem weylShift_weylShift (v w : A × A) (x : A → B) :
    weylShift v (weylShift w x) =
      KC.phase (-(psPair v w) / 2) • weylShift (v + w) x := by
  funext q
  have e : pairZ v.2 (q - (1/2 : K) • v.1) +
        pairZ w.2 (q - v.1 - (1/2 : K) • w.1) =
      -(psPair v w) / 2 + pairZ (v+w).2 (q - (1/2 : K) • (v+w).1) := by
    simp only [psPair, Prod.snd_add, Prod.fst_add, pairZ_add_left, pairZ_sub_right,
      pairZ_smul_right, pairZ_add_right, pairZ_comm v.1 w.2]
    ring
  rw [weylShift, weylShift, Pi.smul_apply, weylShift, ← mul_smul, ← mul_smul, ← KC.phase_add,
    e, KC.phase_add, sub_sub, Prod.fst_add]

theorem weylShift_comm (v w : A × A) (x : A → B) :
    weylShift v (weylShift w x) =
      KC.phase (-psPair v w) • weylShift w (weylShift v x) := by
  rw [weylShift_weylShift, weylShift_weylShift, ← mul_smul, ← KC.phase_add, psPair_swap w v,
    show -psPair v w + - -psPair v w / 2 = -psPair v w / 2 by ring, add_comm w v]

@[simp] theorem weylShift_neg_weylShift (v : A × A) (x : A → B) :
    weylShift (-v) (weylShift v x) = x := by
  rw [weylShift_weylShift]
  simp

@[simp] theorem weylShift_weylShift_neg (v : A × A) (x : A → B) :
    weylShift v (weylShift (-v) x) = x := by
  rw [weylShift_weylShift]
  simp

variable [Module K B] [Prices B] [Arcs B] [Cart B] [IsScalarTower K KC B] [UnitaryCart B]

theorem knorm_weylShift (v : A × A) (x : A → B) (q : A) :
    knorm (weylShift v x q) = knorm (x (q - v.1)) := by
  rw [weylShift, knorm_smul, KC.abs_phase, one_mul]

theorem kip_weylShift (v : A × A) (x y : A → B) (q : A) :
    kip (weylShift v x q) (weylShift v y q) = kip (x (q - v.1)) (y (q - v.1)) := by
  rw [weylShift, weylShift, kip_smul_left, kip_smul_right, KC.conj_phase, ← mul_assoc,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

theorem price_weylShift_iff {v : A × A} {x : A → B} {a : ℝ} :
    Price a (weylShift v x) ↔ Price a x := by
  change (∀ q, Price a (weylShift v x q)) ↔ ∀ q, Price a (x q)
  simp only [← price_knorm_iff (A:=B), knorm_weylShift]
  exact (Equiv.subRight v.1).forall_congr_right (q:=fun q => Price a (knorm (x q)))

end

/-! ## Sesquilinearity -/

section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B]

theorem kwig_add_left (x y z : A → B) :
    kwig (x + y) z = kwig x z + kwig y z := by
  funext
  simp only [kwig, Pi.add_apply, kip_add_right, fourierZ_add, smul_add]

theorem kwin_add_left (x y z : A → B) :
    kwin (x + y) z = kwin x z + kwin y z := by
  funext
  simp only [kwin, Pi.add_apply, weylShift_add, kip2_add_left]

theorem kwig_add_right (x y z : A → B) :
    kwig x (y + z) = kwig x y + kwig x z := by
  funext
  simp only [kwig, Pi.add_apply, kip_add_left, fourierZ_add, smul_add]

theorem kwin_add_right (x y z : A → B) :
    kwin x (y + z) = kwin x y + kwin x z := by
  funext
  simp only [kwin, Pi.add_apply, kip2_add_right]

theorem kwig_real_left (c : K) (x y : A → B) :
    kwig (c • x) y = c • kwig x y := by
  funext
  simp only [kwig, Pi.smul_apply, kip_real_right, fourierZ_smul_k]
  exact smul_comm ..

theorem kwin_real_right (x : A → B) (c : K) (y : A → B) :
    kwin x (c • y) = c • kwin x y :=
  funext fun _ => kip2_real_right ..

@[simp] theorem kwin_zero (x y : A → B) : kwin x y 0 = kip2 x y := by
  rw [kwin, weylShift_zero_left]

variable [UnitaryCart B]

theorem kwig_real_right (x : A → B) (c : K) (y : A → B) :
    kwig x (c • y) = c • kwig x y := by
  funext
  simp only [kwig, Pi.smul_apply, kip_real_left, fourierZ_smul_k]
  exact smul_comm ..

/-- As a bilinear map over K. -/
@[expose] def kwigLinear : (A → B) →ₗ[K] (A → B) →ₗ[K] (A × A → KC) where
  toFun x :=
    { toFun := kwig x
      map_add' := kwig_add_right x
      map_smul' := kwig_real_right x }
  map_add' x y := LinearMap.ext (kwig_add_left x y)
  map_smul' c x := LinearMap.ext (kwig_real_left c x)

@[simp] theorem kwigLinear_apply (x y : A → B) :
    kwigLinear x y = kwig x y := rfl

@[simp] theorem kwig_zero_left (y : A → B) : kwig 0 y = 0 :=
  map_zero (kwigLinear.flip y)

@[simp] theorem kwig_zero_right (x : A → B) : kwig x 0 = 0 :=
  map_zero (kwigLinear x)

@[simp] theorem kwig_neg_left (x y : A → B) : kwig (-x) y = -kwig x y :=
  map_neg (kwigLinear.flip y) x

@[simp] theorem kwig_neg_right (x y : A → B) : kwig x (-y) = -kwig x y :=
  map_neg (kwigLinear x) y

theorem kwig_sub_left (x y z : A → B) :
    kwig (x - y) z = kwig x z - kwig y z :=
  map_sub (kwigLinear.flip z) x y

theorem kwig_sub_right (x y z : A → B) :
    kwig x (y - z) = kwig x y - kwig x z :=
  map_sub (kwigLinear x) y z

variable [IsScalarTower K KC B]

theorem kwin_real_left (c : K) (x y : A → B) :
    kwin (c • x) y = c • kwin x y := by
  funext
  simp only [kwin, Pi.smul_apply, weylShift_real, kip2_real_left]

theorem kwig_smul_left (c : KC) (x y : A → B) :
    kwig (c • x) y = c • kwig x y := by
  funext
  simp only [kwig, Pi.smul_apply, kip_smul_right, ← smul_eq_mul, fourierZ_smul]
  exact smul_comm ..

theorem kwig_smul_right (x : A → B) (c : KC) (y : A → B) :
    kwig x (c • y) = conj c • kwig x y := by
  funext
  simp only [kwig, Pi.smul_apply, kip_smul_left, ← smul_eq_mul, fourierZ_smul]
  exact smul_comm ..

theorem kwin_smul_left (c : KC) (x y : A → B) :
    kwin (c • x) y = conj c • kwin x y := by
  funext
  rw [kwin, weylShift_smul, kip2_smul_left]
  rfl

theorem kwin_smul_right (x : A → B) (c : KC) (y : A → B) :
    kwin x (c • y) = c • kwin x y :=
  funext fun _ => kip2_smul_right ..

theorem kwin_weylShift_left (x y : A → B) (v w : A × A) :
    kwin (weylShift v x) y w =
      KC.phase (psPair w v / 2) * kwin x y (w + v) := by
  rw [kwin, weylShift_weylShift, kip2_smul_left, KC.conj_phase, neg_div, neg_neg]
  rfl

/-- As a bilinear map over K. -/
@[expose] def kwinLinear : (A → B) →ₗ[K] (A → B) →ₗ[K] (A × A → KC) where
  toFun x :=
    { toFun := kwin x
      map_add' := kwin_add_right x
      map_smul' := kwin_real_right x }
  map_add' x y := LinearMap.ext (kwin_add_left x y)
  map_smul' c x := LinearMap.ext (kwin_real_left c x)

@[simp] theorem kwinLinear_apply (x y : A → B) :
    kwinLinear x y = kwin x y := rfl

@[simp] theorem kwin_zero_left (y : A → B) : kwin 0 y = 0 :=
  map_zero (kwinLinear.flip y)

@[simp] theorem kwin_zero_right (x : A → B) : kwin x 0 = 0 :=
  map_zero (kwinLinear x)

@[simp] theorem kwin_neg_left (x y : A → B) : kwin (-x) y = -kwin x y :=
  map_neg (kwinLinear.flip y) x

@[simp] theorem kwin_neg_right (x y : A → B) : kwin x (-y) = -kwin x y :=
  map_neg (kwinLinear x) y

theorem kwin_sub_left (x y z : A → B) :
    kwin (x - y) z = kwin x z - kwin y z :=
  map_sub (kwinLinear.flip z) x y

theorem kwin_sub_right (x y z : A → B) :
    kwin x (y - z) = kwin x y - kwin x z :=
  map_sub (kwinLinear x) y z

/-- Multiplication by a chirp. The difference condition holds for affine quadratic
phases; `P q` is the gradient. -/
theorem kwig_chirp (x y : A → B) (f : A → K) (P : A → A)
    (hf : ∀ q t, f (q + (1/2 : K) • t) - f (q - (1/2 : K) • t) = pairZ (P q) t)
    (v : A × A) :
    kwig (fun q ↦ KC.phase (f q) • x q) (fun q ↦ KC.phase (f q) • y q) v =
      kwig x y (v.1, v.2 - P v.1) := by
  simp only [kwig, kip_smul_right, kip_smul_left, KC.conj_phase, ← mul_assoc,
    ← KC.phase_add, ← sub_eq_add_neg, hf]
  rw [← fourierZ_modulate]
  rfl

/-- Quadratic chirp. -/
theorem kwig_chirp_quadratic (x y : A → B) (P : A →ₗ[K] A)
    (hP : ∀ q t, pairZ (P q) t = pairZ q (P t)) (v : A × A) :
    kwig (fun q ↦ KC.phase (pairZ (P q) q / 2) • x q)
         (fun q ↦ KC.phase (pairZ (P q) q / 2) • y q) v =
      kwig x y (v.1, v.2 - P v.1) := by
  refine kwig_chirp x y (fun q ↦ pairZ (P q) q / 2) P ?_ v
  intro q t
  simp only [map_add, map_sub, map_smul, pairZ_add_left, pairZ_sub_left, pairZ_add_right,
    pairZ_sub_right, pairZ_smul_left, pairZ_smul_right]
  rw [hP t q, pairZ_comm t]
  ring

end

/-! ## Components -/

section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B]

theorem kwig_apply (x y : A → B) (v : A × A) :
    kwig x y v = (fourierScale A ^ 2) •
      ∫ᶻ t, KC.phase (-pairZ v.2 t) *
        kip (y (v.1 - (1/2 : K) • t)) (x (v.1 + (1/2 : K) • t)) := by
  rw [kwig, fourierZ_apply, sq, mul_smul]
  rfl

theorem kwig_pi {ι : Type} [Fintype ι] {C : ι → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] [∀ i, Cart (C i)] [∀ i, Module KC (C i)]
    (x y : A → ∀ i, C i) :
    kwig x y = ∑ i, kwig (fun q ↦ x q i) (fun q ↦ y q i) := by
  funext v
  simp only [kwig_apply, kip_pi, Finset.sum_apply, Finset.mul_sum, integralZ_sum, Finset.smul_sum]

theorem kwig_matrix {m n : Type} [Fintype m] [Fintype n] (x y : A → Matrix m n B) :
    kwig x y = ∑ i, ∑ j, kwig (fun q ↦ x q i j) (fun q ↦ y q i j) := by
  funext v
  simp only [kwig_apply, kip_matrix, Finset.sum_apply, Finset.mul_sum, integralZ_sum,
    Finset.smul_sum]

theorem kwig_prod {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]
    [Cart C] [Module KC C] (x y : A → B × C) :
    kwig x y = kwig (fun q ↦ (x q).1) (fun q ↦ (y q).1) +
      kwig (fun q ↦ (x q).2) (fun q ↦ (y q).2) := by
  funext v
  simp only [kwig, kip_prod, Pi.add_apply, fourierZ_add, smul_add]

theorem kwin_pi {ι : Type} [Fintype ι] {C : ι → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] [∀ i, Cart (C i)] [∀ i, Module KC (C i)]
    (x y : A → ∀ i, C i) :
    kwin x y = ∑ i, kwin (fun q ↦ x q i) (fun q ↦ y q i) := by
  funext v
  rw [Finset.sum_apply]
  exact kip2_pi ..

theorem kwin_matrix {m n : Type} [Fintype m] [Fintype n] (x y : A → Matrix m n B) :
    kwin x y = ∑ i, ∑ j, kwin (fun q ↦ x q i j) (fun q ↦ y q i j) := by
  funext v
  simp only [Finset.sum_apply]
  exact kip2_matrix ..

theorem kwin_prod {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]
    [Cart C] [Module KC C] (x y : A → B × C) :
    kwin x y = kwin (fun q ↦ (x q).1) (fun q ↦ (y q).1) +
      kwin (fun q ↦ (x q).2) (fun q ↦ (y q).2) :=
  funext fun _ => kip2_prod ..

/-! ## Support in position -/

theorem exists_of_kwig_ne_zero {x y : A → B} {v : A × A} (h : kwig x y v ≠ 0) :
    ∃ t, x (v.1 + t) ≠ 0 ∧ y (v.1 - t) ≠ 0 := by
  by_contra! hall
  apply h
  have e (t : A) : kip (y (v.1 - t)) (x (v.1 + t)) = 0 := by
    by_cases hx : x (v.1 + t) = 0
    · rw [hx, kip_zero_right]
    · rw [hall t hx, kip_zero_left]
  simp only [kwig, e, fourierZ_zero, smul_zero]

theorem exists_of_kwin_ne_zero {x y : A → B} {v : A × A} (h : kwin y x v ≠ 0) :
    ∃ q, x q ≠ 0 ∧ y (q - v.1) ≠ 0 := by
  by_contra! hall
  apply h
  have e (q : A) : kip (weylShift v y q) (x q) = 0 := by
    by_cases hx : x q = 0
    · rw [hx, kip_zero_right]
    · rw [weylShift, hall q hx, smul_zero, kip_zero_left]
  simp only [kwin, kip2, e, integralZ_zero]

/-! ## Synthesis and generators -/

/-- Synthesis (window, coefficients). -/
@[expose] def kwinSynth (h : A → B) (c : A × A → KC) (q : A) : B :=
  (fourierScale A ^ 2) • ∫ᶻ v, c v • weylShift v h q

/-- Self-adjoint generator, corresponding to the linear function `psPair v`. -/
@[expose] def weylGen (v : A × A) (x : A → B) (q : A) : B :=
  (-KC.I) • difZ x q v.1 - pairZ v.2 q • x q

end

/-! ## Linear changes between different shapes -/

section

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem kAdj_trans (e : A ≃ₗ[K] B) (f : B ≃ₗ[K] C) :
    kAdj (e.trans f) = (kAdj f).trans (kAdj e) :=
  LinearEquiv.ext fun _ => pairZ_left_ext fun _ => by
    simp only [LinearEquiv.trans_apply, pairZ_kAdj_left]

/-- Absolute determinant in Cartesian shapes. -/
@[expose] def kAbsDet (e : A ≃ₗ[K] B) : K :=
  K.sqrt |LinearMap.det (e.trans (kAdj e)).toLinearMap|

theorem kAbsDet_pos (e : A ≃ₗ[K] B) : 0 < kAbsDet e := by
  rw [kAbsDet, K.sqrt_pos, abs_pos, ← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem kAbsDet_end (e : A ≃ₗ[K] A) : kAbsDet e = |LinearMap.det e.toLinearMap| := by
  rw [kAbsDet, LinearEquiv.coe_trans, LinearMap.det_comp, det_kAdj, abs_mul, ← sq,
    K.sqrt_sq (abs_nonneg _)]

@[simp] theorem kAbsDet_refl : kAbsDet (LinearEquiv.refl K A) = 1 := by
  rw [kAbsDet_end]
  exact (congrArg abs LinearMap.det_id).trans abs_one

omit [Prices A] [Arcs A] [Cart A] [Prices B] [Arcs B] [Cart B] in
private theorem det_trans_comm (e : A ≃ₗ[K] B) (f : B ≃ₗ[K] A) :
    LinearMap.det (e.trans f).toLinearMap = LinearMap.det (f.trans e).toLinearMap := by
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro x
  change e (f (e (e.symm x))) = e (f x)
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem kAbsDet_kAdj (e : A ≃ₗ[K] B) : kAbsDet (kAdj e) = kAbsDet e := by
  rw [kAbsDet, kAbsDet, kAdj_kAdj, det_trans_comm]

theorem kAbsDet_trans (e : A ≃ₗ[K] B) (f : B ≃ₗ[K] C) :
    kAbsDet (e.trans f) = kAbsDet e * kAbsDet f := by
  rw [← kAbsDet_kAdj e, kAbsDet, kAbsDet, kAbsDet, kAdj_kAdj, kAdj_trans,
    LinearEquiv.trans_assoc, det_trans_comm, ← LinearEquiv.trans_assoc f,
    LinearEquiv.trans_assoc (f.trans _), LinearEquiv.coe_trans, LinearMap.det_comp, abs_mul,
    K.sqrt_mul (abs_nonneg _)]

@[simp] theorem kAbsDet_symm (e : A ≃ₗ[K] B) : kAbsDet e.symm = (kAbsDet e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← kAbsDet_trans, LinearEquiv.symm_trans_self, kAbsDet_refl])

theorem kAbsDet_of_orth {e : A ≃ₗ[K] B} (h : ∀ x y, pairZ (e x) (e y) = pairZ x y) :
    kAbsDet e = 1 := by
  have he : e.trans (kAdj e) = LinearEquiv.refl K _ :=
    LinearEquiv.ext fun _ => pairZ_left_ext fun _ => by
      rw [LinearEquiv.trans_apply, pairZ_kAdj_left, h]
      rfl
  rw [kAbsDet, he, LinearEquiv.refl_toLinearMap, LinearMap.det_id, abs_one, K.sqrt_one]

@[simp] theorem kAbsDet_psJ : kAbsDet (psJ (A:=A)) = 1 :=
  kAbsDet_of_orth kOrth_psJ

theorem kAbsDet_of_sympl {e : (A × A) ≃ₗ[K] (B × B)}
    (h : ∀ v w, psPair (e v) (e w) = psPair v w) :
    kAbsDet e = 1 := by
  have he : (e.trans psJ).trans (kAdj e) = psJ :=
    LinearEquiv.ext fun _ => pairZ_left_ext fun _ => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, pairZ_kAdj_left, pairZ_psJ, h,
        pairZ_psJ]
  have hh := congrArg kAbsDet he
  rw [kAbsDet_trans, kAbsDet_trans, kAbsDet_kAdj, kAbsDet_psJ,
    kAbsDet_psJ, mul_one, ← sq] at hh
  exact (sq_eq_sq₀ (kAbsDet_pos e).le zero_le_one).mp (hh.trans (one_pow 2).symm)

theorem finrank_cart : Module.finrank K A = Nat.card (Cart.Index A) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [(Cart.coord (A:=A)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

theorem fourierScale_congr (e : A ≃ₗ[K] B) : fourierScale A = fourierScale B := by
  rw [fourierScale, fourierScale, ← finrank_cart, ← finrank_cart, e.finrank_eq]

theorem exists_reindex (e : A ≃ₗ[K] B) : ∃ σ : A ≃ₗ[K] B, Cart.Reindex σ := by
  have h := e.finrank_eq
  rw [finrank_cart, finrank_cart] at h
  obtain ⟨σ⟩ := Finite.card_eq.mp h.symm
  refine ⟨(Cart.coord.trans (LinearEquiv.funCongrLeft K K σ)).trans Cart.coord.symm, σ, ?_⟩
  intro x i
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem pairZ_reindex {f : A → B} (hf : Cart.Reindex f) (x y : A) :
    pairZ (f x) (f y) = pairZ x y := by
  let := Fintype.ofFinite (Cart.Index A)
  let := Fintype.ofFinite (Cart.Index B)
  obtain ⟨σ, hs⟩ := hf
  rw [pairZ_eq, pairZ_eq]
  exact Fintype.sum_equiv σ _ _ (fun i => by rw [hs, hs])

variable {R S T : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
  [IntegrationTheory] [LinChangeTheory]

include R

theorem volumeZ_comp_linearEquiv' {f : B → C} (hf : IntegrableZ f volumeZ)
    (e : A ≃ₗ[K] B) :
    (∫ᶻ x, f (e x)) = (kAbsDet e)⁻¹ • ∫ᶻ y, f y := by
  obtain ⟨σ, hs⟩ := exists_reindex e.symm
  have hd : kAbsDet σ = 1 := kAbsDet_of_orth (pairZ_reindex hs)
  rw [← volumeZ_reindex hs (hf.comp_linearEquiv e)]
  change (∫ᶻ x, f ((σ.trans e) x)) = _
  rw [volumeZ_comp_linearEquiv hf, ← kAbsDet_end, kAbsDet_trans, hd, one_mul]

theorem volumeZ_comp_sympl {f : B × B → C} (hf : IntegrableZ f volumeZ)
    {e : (A × A) ≃ₗ[K] (B × B)} (he : ∀ v w, psPair (e v) (e w) = psPair v w) :
    (∫ᶻ v, f (e v)) = ∫ᶻ w, f w := by
  rw [volumeZ_comp_linearEquiv' hf, kAbsDet_of_sympl he, inv_one, one_smul]

variable [Module KC C] [IsScalarTower K KC C]

theorem fourierZ_comp_linearEquiv {x : B → C} (hx : IntegrableZ x volumeZ)
    (e : A ≃ₗ[K] B) (p : A) :
    fourierZ (fun q ↦ x (e q)) p =
      (kAbsDet e)⁻¹ • fourierZ x ((kAdj e).symm p) := by
  set r := (kAdj e).symm p
  have h : IntegrableZ (fun q ↦ KC.phase (-pairZ r q) • x q) volumeZ :=
    ⟨((LiftsOn.const r).pairZ .id).neg.phase.csmul hx.lifts,
      hx.support.of_support (by intro _ _ he; simp only [he, smul_zero])⟩
  rw [fourierZ_apply, fourierZ_apply, fourierScale_congr e, smul_comm (kAbsDet e)⁻¹,
    ← volumeZ_comp_linearEquiv' h]
  simp only [← pairZ_kAdj_left, r, LinearEquiv.apply_symm_apply]

end

end Pack
end

section
namespace ZoomCalc
open Pack
open scoped ComplexConjugate

/-! ## Action on soft packets -/

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]
variable {x y : A → B} {p r : ℝ}

theorem LiftsOn.weylShift {α T : Type} [Reps α T] {s : Set α}
    {v : α → A × A} {x : α → A → B} {q : α → A}
    (hv : LiftsOn v s) (hx : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ)) (hq : LiftsOn q s) :
    LiftsOn (fun t ↦ weylShift (v t) (x t) (q t)) s :=
  (hv.snd.pairZ (hq.sub ((LiftsOn.const (1/2 : K)).smul hv.fst))).phase.csmul
    (hx.comp (LiftsOn.id.pair (hq.sub hv.fst)) (fun _ ht => ⟨ht, Set.mem_univ _⟩))

section
variable [ElemTheory]

theorem PhaseBand.weylShift (hx : PhaseBand p r x) {v : A × A}
    (hv : Price (-p) v.1) (hw : Price (-r) v.2) :
    PhaseBand p r (weylShift v x) := by
  have e : Pack.weylShift v x = fun q ↦ KC.phase (pairZ v.2 q) •
      KC.phase (pairZ v.2 (-((1/2 : K) • v.1))) • x (q + -v.1) := by
    funext
    simp only [Pack.weylShift, sub_eq_add_neg, pairZ_add_right, KC.phase_add, mul_smul]
  rw [e]
  exact ((hx.translate hv.neg).const_smul _).modulate hw

theorem PhaseBand.band_weylShift (hx : Band p x) {v} (hv : Price (-p) v) :
    Band p (Pack.weylShift v x) :=
  hx.weylShift hv.fst hv.snd

theorem SoftZ.weylShift (hx : SoftZ x) (v : A × A) : SoftZ (weylShift v x) := by
  obtain ⟨p, hx⟩ := hx
  obtain ⟨q, hv⟩ := ZoomCalc.exists_price v
  have hp := le_max_left p (-q)
  exact ((hx.mono hp hp).band_weylShift (hv.mono (neg_le.mpr (le_max_right ..)))).softZ

end

section
namespace SoftZ

variable [UnitaryCart B]

variable [IntegrationTheory]

theorem kip2_weylShift (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    kip2 (Pack.weylShift v x) (Pack.weylShift v y) = kip2 x y := by
  simp only [kip2, kip_weylShift, sub_eq_add_neg]
  exact volumeZ_translate _ (hx.bilinear hy kipLinear).integrableZ

variable [ElemTheory]

theorem kip2_weylShift_left (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    kip2 (Pack.weylShift v x) y = kip2 x (Pack.weylShift (-v) y) := by
  rw [← hx.kip2_weylShift (hy.weylShift (-v)) v, weylShift_weylShift_neg]

theorem conj_kwin (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    conj (Pack.kwin x y v) = Pack.kwin y x (-v) := by
  rw [Pack.kwin, hx.kip2_weylShift_left hy, kip2_conj_symm]
  rfl

theorem kwin_weylShift_right (hx : SoftZ x) (hy : SoftZ y) (v w : A × A) :
    Pack.kwin x (Pack.weylShift v y) w =
      KC.phase (psPair w v / 2) * Pack.kwin x y (w - v) := by
  rw [← neg_neg w, ← (hy.weylShift v).conj_kwin hx, kwin_weylShift_left, map_mul, hy.conj_kwin hx,
    KC.conj_phase, psPair_neg_left, neg_div, neg_neg, neg_add, neg_neg, sub_eq_add_neg]

end SoftZ
end

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem PhaseBand.weylGen (hx : PhaseBand p r x) (v : A × A) :
    PhaseBand p r (weylGen v x) :=
  ((hx.difZ _).const_smul _).sub (hx.smul_of_right
    ((LiftsOn.const _).pairZ .id) (fun _ => .linear .id (pairZLinear _)))

theorem SoftZ.weylGen (hx : SoftZ x) (v : A × A) : SoftZ (weylGen v x) :=
  let ⟨_, hx⟩ := hx
  (hx.weylGen v).softZ

end

end ZoomCalc
end

section
namespace Pack
open ZoomCalc

section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B]

omit [Arcs B] [Cart B] in
theorem weylGen_momentum (t : A) (x : A → B) :
    weylGen (t,0) x = fun q ↦ (-KC.I) • difZ x q t := by
  funext
  simp [weylGen]

theorem weylGen_position (t : A) (x : A → B) :
    weylGen (0,-t) x = fun q ↦ pairZ t q • x q := by
  funext
  simp [weylGen, difZ_dir_zero]

@[simp] theorem weylGen_zero_left (x : A → B) : weylGen 0 x = 0 := by
  funext
  simp [weylGen, difZ_dir_zero]

@[simp] theorem weylGen_zero (v : A × A) : weylGen v (0 : A → B) = 0 := by
  funext q
  simp only [weylGen, Pi.zero_apply, smul_zero, sub_zero]
  rw [show (0 : A → B) = fun _ ↦ 0 from rfl, difZ_const, smul_zero]

end
end Pack
end

section
namespace ZoomCalc.SoftZ
open Pack

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B]
variable {R S : Type} [Reps A R] [Reps B S]
variable {x y : A → B} [ArcTheory]

theorem weylGen_add (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    Pack.weylGen v (x + y) = Pack.weylGen v x + Pack.weylGen v y := by
  funext q
  have hd : ZoomCalc.difZ (x + y) q v.1 = _ := (hx.holAt q).difZ_add (hy.holAt q) v.1
  simp only [Pack.weylGen, hd, Pi.add_apply, smul_add]
  exact add_sub_add_comm ..

theorem weylGen_add_left (hx : SoftZ x) (v w : A × A) :
    Pack.weylGen (v + w) x = Pack.weylGen v x + Pack.weylGen w x := by
  funext q
  simp only [Pack.weylGen, Prod.fst_add, Prod.snd_add, (hx.holAt q).difZ_dir_add, pairZ_add_left,
    smul_add, add_smul, Pi.add_apply]
  exact add_sub_add_comm ..

theorem weylGen_sub (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    Pack.weylGen v (x - y) = Pack.weylGen v x - Pack.weylGen v y := by
  funext q
  have hd : ZoomCalc.difZ (x - y) q v.1 = _ := (hx.holAt q).difZ_sub (hy.holAt q) v.1
  simp only [Pack.weylGen, hd, Pi.sub_apply, smul_sub]
  exact sub_sub_sub_comm ..

variable [IsScalarTower K KC B]

theorem weylGen_smul_left (hx : SoftZ x) (c : K) (v : A × A) :
    Pack.weylGen (c • v) x = c • Pack.weylGen v x := by
  funext q
  simp only [Pack.weylGen, Prod.smul_fst, Prod.smul_snd, (hx.holAt q).difZ_dir_smul,
    pairZ_smul_left, Pi.smul_apply, mul_smul, smul_sub]
  rw [smul_comm]

theorem weylGen_smul (hx : SoftZ x) (v : A × A) (c : KC) :
    Pack.weylGen v (c • x) = c • Pack.weylGen v x := by
  funext q
  have hd : ZoomCalc.difZ (c • x) q v.1 = c • ZoomCalc.difZ x q v.1 :=
    (hx.holAt q).difZ_linear (smulBilinearZ KC B c) v.1
  simp only [Pack.weylGen, hd, Pi.smul_apply, smul_sub]
  rw [smul_comm (-KC.I) c, smul_comm (pairZ v.2 q) c]

theorem weylGen_real (hx : SoftZ x) (v : A × A) (c : K) :
    Pack.weylGen v (c • x) = c • Pack.weylGen v x := by
  simpa only [IsScalarTower.algebraMap_smul] using hx.weylGen_smul v (algebraMap K KC c)

end ZoomCalc.SoftZ
end

section
namespace Pack
open ZoomCalc
open scoped ComplexConjugate

/-! ## Phase-space calculus -/

-- Local shorthand for Cartesian shapes with representation

local macro "∀shape " A:ident R:ident ", " t:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $t)
local macro "∀unit " B:ident S:ident ", " t:term : term =>
  `(∀shape $B $S, ∀ [Module KC $B] [IsScalarTower K KC $B] [UnitaryCart $B], $t)
local macro "∀packet " A:ident B:ident ", " t:term : term =>
  `(∀ [Zoom], ∀shape $A R, ∀unit $B S, $t)

/-- Wigner and short-time Fourier transforms on soft packets. -/
class PhaseTheory : Prop where
  -- Weyl shifts
  fourierZ_weylShift : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ v, fourierZ (weylShift v x) = weylShift (-psJ v) (fourierZ x)

  -- Basic identities
  conj_kwig : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v, conj (kwig x y v) = kwig y x v

  kernel_kwig : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ q t,
      (∫ᶻ p, KC.phase (pairZ p t) * kwig x y (q,p)) =
        kip (y (q - (1/2 : K) • t)) (x (q + (1/2 : K) • t))

  kwin_eq_integralZ_kwig : ∀packet A B, ∀ {y x : A → B},
    SoftZ y → SoftZ x → ∀ v,
      kwin y x v = ∫ᶻ w, KC.phase (psPair v w) * kwig x y w

  kwig_eq_integralZ_kwin : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ w,
      kwig x y w = (fourierScale A ^ 4) • ∫ᶻ v, KC.phase (-psPair v w) * kwin y x v

  -- Shifted parity
  kwig_eq_kwin : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v, kwig x y v =
      (2 ^ Nat.card (Cart.Index A) * fourierScale A ^ 2) •
        kwin (fun q ↦ y (-q)) x ((2 : K) • v)

  -- Covariance
  kwig_weylShift_left : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v w, kwig (weylShift v x) y w =
      KC.phase (-psPair v w) * kwig x y (w - (1/2 : K) • v)

  /-- Symplectic covariance criterion (can be applied even to single pairs). -/
  kwig_sympl' : ∀packet A B, ∀shape D U, ∀unit C T,
    ∀ {x y : A → B} {x' y' : D → C},
    SoftZ x → SoftZ y → SoftZ x' → SoftZ y' →
    ∀ e : (A × A) ≃ₗ[K] (D × D), (∀ v w, psPair (e v) (e w) = psPair v w) →
    (∀ v, kwin y' x' (e v) = kwin y x v) → ∀ w, kwig x' y' (e w) = kwig x y w

  kwig_fourierZ : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v, kwig (fourierZ x) (fourierZ y) v = kwig x y (psJ v)

  kwig_comp_linearEquiv : ∀packet A B, ∀shape D U, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ (e : D ≃ₗ[K] A) v,
      kwig (fun q ↦ x (e q)) (fun q ↦ y (e q)) v =
        (kAbsDet e)⁻¹ • kwig x y (e v.1, (kAdj e).symm v.2)

  kwig_fourierZSND : ∀packet A B, ∀shape D U, ∀ {x y : A × D → B},
    SoftZ x → SoftZ y → ∀ v, kwig (fourierZSND x) (fourierZSND y) v =
      kwig x y ((v.1.1, -v.2.2), (v.2.1, v.1.2))

  marginal_kwig_fst : ∀packet A B, ∀shape D U, ∀ {x y : A × D → B},
    SoftZ x → SoftZ y → ∀ q η, (∫ᶻ ξ, kwig x y (q,(ξ,η))) =
      kwig (fun r ↦ x (q.1,r)) (fun r ↦ y (q.1,r)) (q.2,η)

  marginal_kwig_snd : ∀packet A B, ∀shape D U, ∀ {x y : A × D → B},
    SoftZ x → SoftZ y → ∀ q ξ, (∫ᶻ η, kwig x y (q,(ξ,η))) =
      kwig (fun r ↦ x (r,q.2)) (fun r ↦ y (r,q.2)) (q.1,ξ)

  kwig_tensor : ∀ [Zoom], ∀shape A₁ R₁, ∀shape A₂ R₂,
    ∀unit B₁ S₁, ∀unit B₂ S₂,
    ∀ {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] [Module KC C]
      {x₁ y₁ : A₁ → B₁} {x₂ y₂ : A₂ → B₂},
    SoftZ x₁ → SoftZ y₁ → SoftZ x₂ → SoftZ y₂ →
    ∀ T : B₁ → B₂ → C, (∀ a b c d, kip (T a b) (T c d) = kip a c * kip b d) →
    ∀ v, kwig (fun q : A₁ × A₂ ↦ T (x₁ q.1) (x₂ q.2)) (fun q ↦ T (y₁ q.1) (y₂ q.2)) v =
      kwig x₁ y₁ (v.1.1, v.2.1) * kwig x₂ y₂ (v.1.2, v.2.2)

  /-- Weighted Cayley formula for affine `f`: assume that the map to midpoints
  has inverse `q ↦ e (q - a)`. -/
  kip2_comp_affine : ∀packet A B, ∀ {x y : A → B} {k : A → KC},
    SoftZ x → SoftZ y → Lifts k →
    ∀ (f : A → A) (e : A ≃ₗ[K] A) (a : A), (∀ q, e ((1/2 : K) • (q + f q) - a) = q) →
      kip2 y (fun q ↦ k q • x (f q)) =
        |LinearMap.det e.toLinearMap| • ∫ᶻ v,
          let q := e (v.1 - a)
          k q * KC.phase (pairZ v.2 (f q - q)) * kwig x y v

  -- Moyal identities and reconstruction (scalar case)
  kip2_kwin : ∀ [Zoom], ∀shape A R, ∀ {h x g y : A → KC},
    SoftZ h → SoftZ x → SoftZ g → SoftZ y →
      kip2 (kwin h x) (kwin g y) = (fourierScale A ^ 2)⁻¹ • (kip2 g h * kip2 x y)

  kip2_kwig : ∀ [Zoom], ∀shape A R, ∀ {x y z w : A → KC},
    SoftZ x → SoftZ y → SoftZ z → SoftZ w →
      kip2 (kwig x y) (kwig z w) = (fourierScale A ^ 2) • (kip2 x z * kip2 w y)

  kip2_kwinSynth : ∀packet A B, ∀ {x h : A → B} {c : A × A → KC},
    SoftZ x → SoftZ h → IntegrableZ c volumeZ →
      kip2 x (kwinSynth h c) = (fourierScale A ^ 2) • kip2 (kwin h x) c

  kwinSynth_kwin : ∀ [Zoom], ∀shape A R, ∀ {g h x : A → KC},
    SoftZ g → SoftZ h → SoftZ x →
      kwinSynth g (kwin h x) = kip2 h g • x

  -- Parameters
  liftsOn_kwig : ∀packet A B,
    ∀ {α T : Type} [Reps α T] {s : Set α} {x y : α → A → B} {p : ℝ},
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    LiftsOn (Function.uncurry y) (s ×ˢ Set.univ) →
    (∀ t ∈ s, ∀ q, x t q ≠ 0 → Price p q) →
    (∀ t ∈ s, ∀ q, y t q ≠ 0 → Price p q) →
      LiftsOn (Function.uncurry (fun t ↦ kwig (x t) (y t))) (s ×ˢ Set.univ)

  liftsOn_kwin : ∀packet A B,
    ∀ {α T : Type} [Reps α T] {s : Set α} {h x : α → A → B} {p : ℝ},
    LiftsOn (Function.uncurry h) (s ×ˢ Set.univ) →
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, ∀ q, x t q ≠ 0 → Price p q) →
      LiftsOn (Function.uncurry (fun t ↦ kwin (h t) (x t))) (s ×ˢ Set.univ)

  arc_kwig : ∀packet A B, ∀ {x y : K → A → B},
    Arc x → Arc y →
    (∀ t ∈ delta, SoftZ (x t)) →
    (∀ t ∈ delta, SoftZ (y t)) →
      Arc (fun t ↦ kwig (x t) (y t))

  arc_kwin : ∀packet A B, ∀ {h x : K → A → B},
    Arc h → Arc x →
    (∀ t ∈ delta, SoftZ (h t)) →
    (∀ t ∈ delta, SoftZ (x t)) →
      Arc (fun t ↦ kwin (h t) (x t))

  arc_weylShift : ∀packet A B, ∀ {x : K → A → B} {p r : ℝ} {v : K → A × A},
    Arc v → Arc x → (∀ t ∈ delta, PhaseBand p r (x t)) →
    (∀ t ∈ delta, Price (-p) (v t).1 ∧ Price (-r) (v t).2) →
    (∀ t ∈ delta, Price r (v t - v 0).1 ∧ Price p (v t - v 0).2) →
      Arc (fun t ↦ weylShift (v t) (x t))

  hasDifZ_kwig_arc : ∀packet A B, ∀ {x y : K → A → B},
    Arc x → Arc y → (∀ t ∈ delta, SoftZ (x t)) → (∀ t ∈ delta, SoftZ (y t)) →
    ∀ v {t}, t ∈ delta → ∀ r,
      HasDifZ (fun t ↦ kwig (x t) (y t) v) t r
        (kwig (fun q ↦ difZ (fun t ↦ x t q) t r) (y t) v +
          kwig (x t) (fun q ↦ difZ (fun t ↦ y t q) t r) v)

  hasDifZ_kwin_arc : ∀packet A B, ∀ {h x : K → A → B},
    Arc h → Arc x → (∀ t ∈ delta, SoftZ (h t)) → (∀ t ∈ delta, SoftZ (x t)) →
    ∀ v {t}, t ∈ delta → ∀ r,
      HasDifZ (fun t ↦ kwin (h t) (x t) v) t r
        (kwin (fun q ↦ difZ (fun t ↦ h t q) t r) (x t) v +
          kwin (h t) (fun q ↦ difZ (fun t ↦ x t q) t r) v)

  -- Generators
  holAt_weylShift : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ z, HolAt (fun z : (A × A) × A ↦ weylShift z.1 x z.2) z

  hasDifZ_weylShift : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ q w v, HasDifZ (fun z ↦ weylShift z x q) w v
      ((-KC.I) • (weylShift w (weylGen v x) q + (psPair v w / 2) • weylShift w x q))

  kip2_weylGen : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v, kip2 (weylGen v x) y = kip2 x (weylGen v y)

  weylGen_weylShift : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ v w, weylGen v (weylShift w x) =
      weylShift w (weylGen v x) + psPair v w • weylShift w x

  kwig_weylGen_left : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v w, kwig (weylGen v x) y w =
      psPair v w • kwig x y w - (KC.I / 2) * difZ (kwig x y) w v

  kwig_weylGen_right : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ v w, kwig x (weylGen v y) w =
      psPair v w • kwig x y w + (KC.I / 2) * difZ (kwig x y) w v

  weylGen_comm : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ v w, weylGen v (weylGen w x) - weylGen w (weylGen v x) =
      KC.I • (psPair v w • x)

  fourierZ_weylGen : ∀packet A B, ∀ {x : A → B},
    SoftZ x → ∀ v, fourierZ (weylGen v x) = weylGen (-psJ v) (fourierZ x)

  price_knorm2_weylGen : ∀packet A B, ∀ {x : A → B} {p r a b : ℝ},
    PhaseBand p r x → Price a (knorm2 x) →
    ∀ {v}, Price (b+r) v.1 → Price (b+p) v.2 →
      Price (a+b) (knorm2 (weylGen v x))

  moment_kwig : ∀packet A B, ∀ {x y : A → B},
    SoftZ x → SoftZ y → ∀ q t, (∫ᶻ p, pairZ p t • kwig x y (q,p)) =
      (kip (y q) (difZ x q t) - kip (difZ y q t) (x q)) / (2 * KC.I)

  -- Preservation of bandwidth
  kwig : ∀packet A B, ∀ {x y : A → B} {p : ℝ},
    Band p x → Band p y → Band p (kwig x y)

  kwin : ∀packet A B, ∀ {x y : A → B} {p : ℝ},
    Band p x → Band p y → Band p (kwin x y)

  kwinSynth : ∀packet A B, ∀ {h : A → B} {p q : ℝ} {c : A × A → KC},
    PhaseBand p q h → Lifts c →
    (∀ v, c v ≠ 0 → Price (-p) v.1 ∧ Price (-q) v.2) →
      PhaseBand p q (kwinSynth h c)

export PhaseTheory (liftsOn_kwig liftsOn_kwin arc_kwig arc_kwin arc_weylShift
  hasDifZ_kwig_arc hasDifZ_kwin_arc)

end Pack
end

section
namespace ZoomCalc
open Pack
open scoped ComplexConjugate

namespace PhaseBand

export Pack.PhaseTheory (kwig kwin kwinSynth price_knorm2_weylGen)

end PhaseBand

namespace SoftZ

export Pack.PhaseTheory (fourierZ_weylShift conj_kwig kernel_kwig
  kwin_eq_integralZ_kwig kwig_eq_integralZ_kwin kwig_eq_kwin
  kwig_weylShift_left kwig_sympl' kwig_fourierZ kwig_comp_linearEquiv
  kwig_fourierZSND marginal_kwig_fst marginal_kwig_snd
  kwig_tensor kip2_comp_affine kip2_kwin kip2_kwig kip2_kwinSynth kwinSynth_kwin
  holAt_weylShift hasDifZ_weylShift kip2_weylGen weylGen_weylShift
  kwig_weylGen_left kwig_weylGen_right weylGen_comm fourierZ_weylGen moment_kwig)

end SoftZ

/-! ## Corollaries -/

variable [Zoom] [PhaseTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {x y : A → B} {p r : ℝ}

theorem SoftZ.kwig (hx : SoftZ x) (hy : SoftZ y) : SoftZ (kwig x y) :=
  let ⟨_, hx, hy⟩ := (hx.bands.and hy.bands).exists
  (hx.kwig hy).softZ

theorem SoftZ.kwin (hx : SoftZ x) (hy : SoftZ y) : SoftZ (kwin x y) :=
  let ⟨_, hx, hy⟩ := (hx.bands.and hy.bands).exists
  (hx.kwin hy).softZ

namespace SoftZ

theorem kwig_sympl {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    [Module KC C] [IsScalarTower K KC C] [UnitaryCart C] {x' y' : A → C} {M : A × A → A × A}
    (hx : SoftZ x) (hy : SoftZ y) (hx' : SoftZ x') (hy' : SoftZ y') (hM : KSympl M)
    (h : ∀ v, Pack.kwin y' x' (M v) = Pack.kwin y x v) (w : A × A) :
    Pack.kwig x' y' (M w) = Pack.kwig x y w :=
  hx.kwig_sympl' hy hx' hy' hM.equiv hM h w

theorem marginal_kwig (hx : SoftZ x) (hy : SoftZ y) (q : A) :
    (∫ᶻ p, Pack.kwig x y (q,p)) = kip (y q) (x q) := by
  simpa only [pairZ_zero_right, KC.phase_zero, one_mul, smul_zero, sub_zero, add_zero] using
    hx.kernel_kwig hy q 0

theorem integralZ_kwig (hx : SoftZ x) (hy : SoftZ y) :
    (∫ᶻ v, Pack.kwig x y v) = kip2 y x := by
  simpa only [kwin_zero, psPair_zero_left, KC.phase_zero, one_mul] using
    (hy.kwin_eq_integralZ_kwig hx 0).symm

section
variable [ElemTheory]

theorem kwig_weylShift_right (hx : SoftZ x) (hy : SoftZ y) (v w : A × A) :
    Pack.kwig x (Pack.weylShift v y) w =
      KC.phase (psPair v w) * Pack.kwig x y (w - (1/2 : K) • v) := by
  rw [← (hy.weylShift v).conj_kwig hx, hy.kwig_weylShift_left hx, map_mul, hy.conj_kwig hx,
    KC.conj_phase, neg_neg]

theorem kwig_weylShift (hx : SoftZ x) (hy : SoftZ y) (v w : A × A) :
    Pack.kwig (Pack.weylShift v x) (Pack.weylShift v y) w = Pack.kwig x y (w - v) := by
  have e : (1/2 : K) + 1/2 = 1 := by norm_num
  rw [hx.kwig_weylShift_left (hy.weylShift v), hx.kwig_weylShift_right hy,
    ← mul_assoc, ← KC.phase_add, psPair_sub_right, psPair_smul_right, psPair_self, mul_zero,
    sub_zero, neg_add_cancel, KC.phase_zero, one_mul, sub_sub, ← add_smul, e, one_smul]

theorem kip2_weylShift_eq_integralZ_kwig [IntegrationTheory]
    (hy : SoftZ y) (hx : SoftZ x) (v : A × A) :
    kip2 y (Pack.weylShift v x) =
      ∫ᶻ w, KC.phase (-psPair v w) * Pack.kwig x y w := by
  simpa only [Pack.kwin, hy.kip2_weylShift_left hx, neg_neg, psPair_neg_left] using
    hy.kwin_eq_integralZ_kwig hx (-v)
end

theorem overlap_kwig {x y : A → KC} (hx : SoftZ x) (hy : SoftZ y) (hne : kip2 x y ≠ 0) :
    ∃ v, Pack.kwig x x v ≠ 0 ∧ Pack.kwig y y v ≠ 0 := by
  have hyx : kip2 y x ≠ 0 := by
    intro hz
    exact hne (by rw [← kip2_conj_symm, hz, map_zero])
  have h : kip2 (Pack.kwig x x) (Pack.kwig y y) ≠ 0 := by
    rw [hx.kip2_kwig hx hy hy]
    exact smul_ne_zero (pow_ne_zero _ (fourierScale_pos _).ne') (mul_ne_zero hne hyx)
  by_contra! hd
  apply h
  rw [kip2]
  have e (v) : kip (Pack.kwig x x v) (Pack.kwig y y v) = 0 := by
    by_cases hv : Pack.kwig x x v = 0
    · rw [hv, kip_zero_left]
    · rw [hd v hv, kip_zero_right]
  simp only [e, integralZ_zero]

theorem psPair_smul_kwig (hx : SoftZ x) (hy : SoftZ y) (v w : A × A) :
    psPair v w • Pack.kwig x y w =
      (1/2 : K) • (Pack.kwig (Pack.weylGen v x) y w + Pack.kwig x (Pack.weylGen v y) w) := by
  rw [hx.kwig_weylGen_left hy, hx.kwig_weylGen_right hy, add_comm _ ((KC.I / 2) * _),
    ← add_assoc, sub_add_cancel, ← two_smul K, ← mul_smul]
  norm_num

theorem band_iff_kwin {h x : A → KC} (hx : SoftZ x) (hh : Band p h) (hu : kip2 h h = 1) :
    Band p x ↔ ∀ v, Pack.kwin h x v ≠ 0 → Price (-p) v := by
  refine ⟨fun hx => (hh.kwin hx).support, fun hs => ?_⟩
  have e := hh.softZ.kwinSynth_kwin hh.softZ hx
  rw [hu, one_smul] at e
  rw [← e]
  exact hh.kwinSynth (hh.softZ.kwin hx).lifts (fun v hn => ⟨(hs v hn).fst, (hs v hn).snd⟩)

variable [IntegrationTheory]

theorem kwinSynth (hx : SoftZ x) {c : A × A → KC} (hc : IntegrableZ c volumeZ) :
    SoftZ (kwinSynth x c) := by
  obtain ⟨hl, p, hs⟩ := integrableZ_volumeZ.mp hc
  obtain ⟨q, hq, hx⟩ := ((Filter.eventually_ge_atTop (-p)).and hx.bands).exists
  refine (hx.kwinSynth hl (fun v hn => ?_)).softZ
  have h := (hs v hn).mono (neg_le.mp hq)
  exact ⟨h.fst, h.snd⟩

omit [PhaseTheory] in
theorem knorm2_weylShift (hx : SoftZ x) (v : A × A) :
    knorm2 (Pack.weylShift v x) = knorm2 x := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, hx.kip2_weylShift hx]

omit [PhaseTheory] [Module KC B] [IsScalarTower K KC B] [UnitaryCart B] in
theorem knorm2_reflect (hx : SoftZ x) :
    knorm2 (fun q ↦ x (-q)) = knorm2 x := by
  have h : SoftZ (fun q ↦ pairZ (x q) (x q)) := hx.bilinear hx pairZLinear
  rw [knorm2, knorm2, volumeZ_neg h.integrableZ]

variable [ElemTheory] [KIPTheory] {a b : ℝ}

omit [PhaseTheory] in
theorem kwin_abs_le (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    (Pack.kwin x y v).abs ≤ knorm2 x * knorm2 y := by
  rw [← hx.knorm2_weylShift v]
  exact (hx.weylShift v).integrableZ.kip2_abs_le hy.integrableZ

omit [PhaseTheory] in
theorem price_kwin (hx : SoftZ x) (hy : SoftZ y)
    (ha : Price a (knorm2 x)) (hb : Price b (knorm2 y)) :
    Price (a+b) (Pack.kwin x y) :=
  fun v => (hx.weylShift v).integrableZ.price_kip2 hy.integrableZ
    ((hx.knorm2_weylShift v).symm ▸ ha) hb

theorem kwig_abs_le (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    (Pack.kwig x y v).abs ≤
      2 ^ Nat.card (Cart.Index A) * fourierScale A ^ 2 * (knorm2 x * knorm2 y) := by
  have hc : 0 ≤ 2 ^ Nat.card (Cart.Index A) * fourierScale A ^ 2 :=
    mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)
  rw [hx.kwig_eq_kwin hy, ← knorm_kc, knorm_smulK, abs_of_nonneg hc,
    knorm_kc, mul_comm (knorm2 x), ← hy.knorm2_reflect]
  exact mul_le_mul_of_nonneg_left (hy.reflect.kwin_abs_le hx _) hc

theorem price_kwig (hx : SoftZ x) (hy : SoftZ y)
    (ha : Price a (knorm2 x)) (hb : Price b (knorm2 y)) :
    Price (a+b) (Pack.kwig x y) := by
  have hc : Price 0 (2 ^ Nat.card (Cart.Index A) * fourierScale A ^ 2) := by
    simpa only [mul_zero, add_zero] using
      ((Price.ofNat 2).pow (Nat.card (Cart.Index A))).mul ((ExactPrice.fourierScale A).price.pow 2)
  intro v
  apply price_norm_iff.mp
  rw [← zero_add (a+b)]
  refine (hc.mul (ha.mul hb)).of_abs_le ?_
  rw [abs_of_nonneg (KC.abs_nonneg _)]
  exact (hx.kwig_abs_le hy v).trans (le_abs_self _)

end SoftZ
end ZoomCalc
end

namespace ZoomCalc

/-! ## Further band calculus with parameters -/

variable [Zoom] [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {p q : ℝ}

theorem phaseBand_difZ_arc [ArcTheory] {x : K → A → B} (ha : Arc x)
    (hx : ∀ t ∈ delta, PhaseBand p q (x t)) {t} (ht : t ∈ delta) (v : K) :
    PhaseBand p q (fun a ↦ difZ (fun t ↦ x t a) t v) := by
  have hs : ∀ᶠ t' in nhdsZ t, t' ∈ delta := WideZ.delta.near ht
  refine ⟨?_, ?_, ?_⟩
  · exact (integrableZ_difZ_arc v (fun a _ => ha.apply a)
      (fun t ht => (hx t ht).integrableZ) ht).lifts
  · intro a h
    by_contra hn
    exact h ((difZ_congr (hs.mono (fun t' ht' => (hx t' ht').eq_zero hn)) v).trans
      (difZ_const ..))
  · intro a c hc hc'
    exact arc_of_hasDifZ (fun s _ => ((ha.apply (c s)).atZ ht).hasDifZ v)
      (((limZ_line t v).tendsto.eventually hs).mono
        (fun _ hu => (hx _ hu).hol a hc hc'))

omit [Module K A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem phaseBand_integralZ [GenericTheory] {α T : Type} [Reps α T]
    {μ : MeasureZ α} [μ.Local] {x : α → A → B}
    (hx : ∀ t ∈ μ.set, PhaseBand p q (x t))
    (hl : LiftsOn (Function.uncurry x) (μ.set ×ˢ Set.univ))
    (hs : SupportFamilyZ (fun a t ↦ x t a) Set.univ μ.set) :
    PhaseBand p q (fun a ↦ ∫ᶻ t, x t a ∂μ) := by
  refine ⟨LiftsOn.integralZ ?_ hs, ?_, ?_⟩
  · exact hl.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2, h.1⟩)
  · intro a h
    by_contra hn
    apply h
    exact (integralZ_congr (fun t ht => (hx t ht).eq_zero hn)).trans (integralZ_zero μ)
  · intro a c hc hc'
    obtain ⟨u, hu, hsub, hs⟩ := hs
    exact arc_integralZ_local (fun t ht => (hx t ht).hol a hc hc')
      (fun _ _ => hl.comp (.pair .id (.const _)) (fun _ h => ⟨h, Set.mem_univ _⟩))
      hu hsub (fun _ _ => hs _ (Set.mem_univ _))

end ZoomCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
