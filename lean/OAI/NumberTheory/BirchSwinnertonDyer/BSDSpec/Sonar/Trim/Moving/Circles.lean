module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Frame

/-!
# Circulant and Fourier coordinates

Quartic identity and frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open Matrix
open scoped ComplexConjugate RealInnerProductSpace

variable {i j k l : Type} [Fintype i] [Fintype j] [Fintype k] [Fintype l]

def power (A : Matrix i j ℂ) := ∑ a, ∑ b, ‖A a b‖^2

def flux (A : Matrix i j ℂ) := power (A * Aᴴ)

theorem power_trace (A : Matrix i j ℂ) :
    power A = (A * Aᴴ).trace.re := by
  simp [trace, power, mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem flux_conjTranspose (A : Matrix i j ℂ) : flux (Aᴴ) = flux A := by
  rw [flux, flux, power_trace, power_trace, conjTranspose_mul, conjTranspose_mul]
  simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma sum_inj {f : k → i} (hf : Function.Injective f)
    (p : i → ℝ) (hp : ∀ a, 0 ≤ p a) : ∑ a, p (f a) ≤ ∑ a, p a := by
  classical
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun a _ _ => hp a)

theorem power_submatrix (A : Matrix i j ℂ) {f : k → i} {g : l → j}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    power (A.submatrix f g) ≤ power A := by
  refine (Finset.sum_le_sum (fun a _ =>
    sum_inj hg (fun b => ‖A (f a) b‖^2) (fun _ => sq_nonneg _))).trans ?_
  exact sum_inj hf (fun i => ∑ a, ‖A i a‖^2) (fun _ => by positivity)

private lemma flux_rows (A : Matrix i j ℂ) {f : k → i} (hf : Function.Injective f) :
    flux (A.submatrix f id) ≤ flux A :=
  power_submatrix (A * Aᴴ) hf hf

theorem flux_submatrix (A : Matrix i j ℂ) {f : k → i} {g : l → j}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    flux (A.submatrix f g) ≤ flux A := by
  refine le_trans ?_ (flux_rows A hf)
  rw [← flux_conjTranspose, ← flux_conjTranspose (A.submatrix f id)]
  exact flux_rows ((A.submatrix f id)ᴴ) hg

open ZMod

variable {n : ℕ} [NeZero n]

section
variable (f g : ZMod n → ℂ)

theorem dft_convolution (b : ZMod n) :
    dft (circulant f *ᵥ g) b = dft f b * dft g b := by
  simp only [dft_apply, smul_eq_mul, mulVec, dotProduct, circulant_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => ?_)
  rw [show Equiv.addRight x y = y+x from rfl, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

theorem dft_star (b : ZMod n) :
    dft (star fun x => f (-x)) b = conj (dft f b) := by
  simp only [dft_apply, smul_eq_mul, map_sum, Pi.star_apply]
  symm
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun y => ?_)
  rw [map_mul, Equiv.neg_apply, neg_neg, neg_mul, AddChar.map_neg_eq_conj _ (-(y*b))]
  rfl

private lemma trace_eq : (circulant f).trace = ∑ b, dft f b := by
  rw [← dft_apply_zero, dft_dft]
  simp [trace, circulant_apply]

theorem power_circulant :
    power (circulant f) = ∑ b, ‖dft f b‖^2 := by
  rw [power_trace, conjTranspose_circulant, circulant_mul, trace_eq]
  simp only [dft_convolution, dft_star, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem parseval_dft :
    (∑ b, ‖dft f b‖^2) = n * ∑ a, ‖f a‖^2 := by
  rw [← power_circulant, power]
  have row (a) : (∑ b, ‖circulant f a b‖^2) = ∑ b, ‖f b‖^2 :=
    Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
  simp [row, -circulant_apply]

theorem flux_circulant :
    flux (circulant f) = ∑ b, ‖dft f b‖^4 := by
  rw [flux, conjTranspose_circulant, circulant_mul, power_circulant]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [dft_convolution, dft_star, norm_mul, Complex.norm_conj]
  ring
end

/-! ## Four directions in the plane -/

abbrev Dir := Bool × Bool

private def rotate : Bool → ℂ →ₗ[ℝ] ℂ
  | false => LinearMap.id
  | true => LinearMap.mulLeft ℝ (⟨1/Real.sqrt 2,1/Real.sqrt 2⟩ : ℂ)

private lemma rotate_norm (b : Bool) (z : ℂ) :
    ‖rotate b z‖^2 = ‖z‖^2 := by
  cases b
  · rfl
  · rw [rotate, LinearMap.mulLeft_apply, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [← sq]
    norm_num

private def proj : Bool → ℂ →ₗ[ℝ] ℝ
  | false => Complex.reLm
  | true => Complex.imLm

private def shadow (b : Dir) := proj b.2 ∘ₗ rotate b.1

private lemma shadow_sq (b : Bool) (z : ℂ) :
    (∑ t : Bool, (shadow (b,t) z)^2) = ‖z‖^2 := by
  rw [← rotate_norm b, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [shadow, proj, sq, add_comm]

private lemma shadow_le (b : Dir) (z : ℂ) :
    (shadow b z)^2 ≤ ‖z‖^2 := by
  rw [← shadow_sq b.1]
  exact Finset.single_le_sum (f := fun t => shadow (b.1,t) z ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b.2)

private lemma shadows_sq (z : ℂ) :
    (∑ b, (shadow b z)^2) = 2 * ‖z‖^2 := by
  simp only [Fintype.sum_prod_type, shadow_sq]
  simp

private lemma shadows_four (z : ℂ) :
    (∑ b, (shadow b z)^4) = 3/2 * ‖z‖^4 := by
  rw [show 4 = 2*2 from rfl, pow_mul ‖z‖, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
  simp [Fintype.sum_prod_type, shadow, proj, rotate, ← mul_add, ← mul_sub,
    mul_pow]
  rw [show (Real.sqrt 2)^4 = 2^2 by rw [show 4=2*2 from rfl, pow_mul]; norm_num]
  ring

abbrev Band (n : ℕ) := ZMod (2*n)
abbrev Tags (n : ℕ) := Band n × Bool
abbrev Electra (n : ℕ) := EuclideanSpace ℝ (Tags n)

omit [NeZero n] in
def pack (x : Electra n) (b : Band n) : ℂ := ⟨x (b,true), x (b,false)⟩

def spokes : Electra n →ₗ[ℝ] (Band n → ℂ) where
  toFun x b := (Real.sqrt n)⁻¹ • pack x b
  map_add' x y := by
    funext b
    rw [Pi.add_apply, ← smul_add]
    rfl
  map_smul' r x := by
    funext b
    rw [Pi.smul_apply, smul_comm (RingHom.id ℝ r)]
    congr 1
    apply Complex.ext <;> simp [pack]

def wheel (x : Electra n) := circulant (spokes x)

omit [NeZero n] in
theorem spokes_sq (x : Electra n) (b : Band n) :
    ‖spokes x b‖^2 = (n:ℝ)⁻¹ * ∑ t : Bool, x (b,t)^2 := by
  rw [show spokes x b = (Real.sqrt n)⁻¹ • pack x b from rfl,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pack,sq]

private def fft : Electra n →ₗ[ℝ] (Band n → ℂ) :=
  dft.toLinearMap.restrictScalars ℝ ∘ₗ spokes

private theorem fft_sq (x : Electra n) :
    ∑ b, ‖fft x b‖^2 = 2 * ‖x‖^2 := by
  change ∑ b, ‖dft (spokes x) b‖^2 = _
  rw [parseval_dft, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [spokes_sq, ← Finset.mul_sum]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_inv_cancel_left₀ (NeZero.ne _)]

private def tap (r : Band n × Dir) : Electra n →ₗ[ℝ] ℝ :=
  shadow r.2 ∘ₗ LinearMap.proj r.1 ∘ₗ fft

private def flash (r : Band n × Dir) : Electra n :=
  (InnerProductSpace.toDual ℝ _).symm (LinearMap.toContinuousLinearMap (tap r))

private lemma flash_eq (r : Band n × Dir) (x : Electra n) :
    ⟪flash r,x⟫ = shadow r.2 (fft x r.1) := by
  rw [flash, InnerProductSpace.toDual_symm_apply]
  rfl

private lemma flash_row (r : Band n × Dir) : ‖flash r‖^2 ≤ 2 := by
  rcases eq_or_lt_of_le (sq_nonneg ‖flash r‖) with h|h
  · rw [← h]; norm_num
  refine le_of_mul_le_mul_right ?_ h
  rw [← sq, ← fft_sq, ← real_inner_self_eq_norm_sq, flash_eq]
  exact (shadow_le ..).trans (Finset.single_le_sum
    (f := fun b => ‖fft (flash r) b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

private lemma flash_total (x : Electra n) :
    (∑ r, ⟪flash r,x⟫^2) = 4 * ‖x‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [flash_eq, shadows_sq, ← Finset.mul_sum, fft_sq]
  ring

private lemma flash_flux (x : Electra n) :
    (∑ r, ⟪flash r,x⟫^4) = 3/2 * flux (wheel x) := by
  rw [wheel, flux_circulant, Fintype.sum_prod_type]
  simp only [flash_eq, shadows_four, ← Finset.mul_sum]
  rfl

theorem spectral_frame :
    ∃ F : Frame (Tags n) (Band n × Dir) n, ∀ x : Electra n,
      F.stat 4 x = flux (wheel x) / n := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have total : ∑ _r : Band n × Dir, (2/3:ℝ)/n = 16/3 := by
    simp [Band, Dir]
    field_simp
    ring
  refine ⟨⟨flash, fun _ => (2/3)/n, fun _ => by positivity, total.le, ?_, flash_row, ?_⟩, ?_⟩
  · rw [total]
    norm_num
  · intro x
    rw [← Finset.mul_sum, flash_total, ← mul_assoc, div_mul_eq_mul_div]
    gcongr
    norm_num
  · intro x
    change (∑ r, ((2/3)/n) * ⟪flash r,x⟫^4) = _
    rw [← Finset.mul_sum, flash_flux]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
