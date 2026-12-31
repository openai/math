module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterCore
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Symmetric powers, coherent state calculus

Concrete SU(2) linear algebra used in Chapter Q of ADS (in particular
for spin-two linear waves). See `Empty.Spin` for conventions and normalization.

* `Spin.spinVec_induction`, `Spin.ext_spinVec` reduce checking identities
  to coherent vectors.
* `Spin.sym_mulVec_spinVec`, `Spin.dot_spinVec`, `Spin.cup_mulVec_spinVec`
  for concise identities in coherent form.
* `S3.spin_*`: our matrices are a unitary representation; conjugation action
  in the basis; corner coefficients.
* `Spin.ext_orbit`: highest-weight orbit spans.
* `Spin.slash_nullVec`: spinor square is a null vector. Dual-pairing
  and Pauli algebra in these conventions. `Spin.spinOne_cross` checks
  the curl sign.
* `Spin.toSTF` and `Spin.ofSTF` identify spin-two basis with symmetric
  traceless matrices (isometry for the Frobenius norm).
* Identification of four real oscillator coordinates with two complex
  spinor coordinates, including O(2) basics.
* Ambient smoothness.

We work mostly with matrices (including transpose, adjoint and Kronecker
product). In particular the top Clebsch–Gordan map `Spin.cup` is just a
rectangular matrix. Its explicit formula maps a coherent to a tensor
of coherents. Checking that it's isometric and intertwines then needs
little computation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section

noncomputable section

open scoped RealArith

open Matrix
open scoped ComplexConjugate Kronecker

-- Split complex polynomial into real pair, then fast real ring arithmetic.

local macro "split_complex" : tactic =>
  `(tactic| (apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]))
local macro "solve_complex" : tactic => `(tactic| (split_complex <;> rarith))

namespace Spin

variable {n : ℕ} {α : Type*}

/-! ## Spin vectors -/

theorem bin_pos (i : Ix n) : 0 < bin n i :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)))

theorem ofReal_bin_ne (i : Ix n) : (bin n i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (bin_pos i).ne'

theorem bin_zero (n : ℕ) : bin n 0 = 1 := by simp [bin]

theorem bin_last (n : ℕ) : bin n (Fin.last n) = 1 := by simp [bin]

theorem bin_rev (i : Ix n) : bin n i.rev = bin n i := by
  have : i.rev.val = n - i.val := by rw [Fin.val_rev]; omega
  unfold bin
  rw [this, Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]

theorem bin_sq (i : Ix n) : bin n i ^ 2 = (n.choose i.val : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg ..)

theorem ofReal_bin_sq (i : Ix n) : (bin n i : ℂ) ^ 2 = n.choose i.val := by
  rw [← Complex.ofReal_pow, bin_sq, Complex.ofReal_natCast]

theorem star_spinVec (n : ℕ) (v : CV 2) : star (spinVec n v) = spinVec n (star v) := by
  funext i
  simp [spinVec]

theorem spinVec_one (v : CV 2) : spinVec 1 v = v := by
  funext i
  fin_cases i <;> simp [spinVec, bin]

theorem spinVec_apply_zero (n : ℕ) (v : CV 2) : spinVec n v 0 = v 0 ^ n := by
  simp [spinVec, bin_zero]

theorem spinVec_apply_last (n : ℕ) (v : CV 2) :
    spinVec n v (Fin.last n) = v 1 ^ n := by simp [spinVec, bin_last]

theorem spinVec_smul (n : ℕ) (z : ℂ) (v : CV 2) :
    spinVec n (z • v) = z ^ n • spinVec n v := by
  funext i
  simp only [spinVec, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [show z ^ n = z ^ (n - i.val) * z ^ i.val by rw [← pow_add, Nat.sub_add_cancel
    (Nat.lt_succ_iff.mp i.isLt)]]
  ac_rfl

theorem spinVec_north (n : ℕ) : spinVec n (Pi.single 0 1) = Pi.single 0 1 := by
  funext i
  by_cases h : i = 0
  · simp [h, spinVec_apply_zero]
  · simp [spinVec, h, show i.val ≠ 0 from fun e => h (Fin.ext e)]

theorem spinVec_south (n : ℕ) :
    spinVec n (Pi.single 1 1) = Pi.single (Fin.last n) 1 := by
  funext i
  by_cases h : i = Fin.last n
  · simp [h, spinVec_apply_last]
  · have : i.val ≠ n := fun e => h (Fin.ext e)
    simp [spinVec, h, zero_pow (show n - i.val ≠ 0 by omega)]

theorem dot_spinVec (n : ℕ) (u v : CV 2) :
    spinVec n u ⬝ᵥ spinVec n v = (u ⬝ᵥ v) ^ n := by
  have hd : u ⬝ᵥ v = u 1 * v 1 + u 0 * v 0 := by rw [dotProduct, Fin.sum_univ_two, add_comm]
  rw [hd, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold spinVec
  rw [← ofReal_bin_sq i, pow_two, mul_pow (u 1), mul_pow (u 0)]
  ac_rfl

theorem star_dot_spinVec (n : ℕ) (u v : CV 2) :
    star (spinVec n u) ⬝ᵥ spinVec n v = (star u ⬝ᵥ v) ^ n := by rw [star_spinVec, dot_spinVec]

/-! ## Spanning -/

/-- Coherent vectors span. -/
theorem exists_sum_spinVec (x : CV (n + 1)) :
    ∃ a : CV (n + 1), x = ∑ i : Ix n, a i • spinVec n (arr2 1 (i.val : ℂ)) := by
  let M : CM (n + 1) := of fun i => spinVec n (arr2 1 (i.val : ℂ))
  have hM : M = vandermonde (fun i => (i.val : ℂ)) * diagonal (fun i => (bin n i : ℂ)) := by
    ext i j : 2
    simp [M, spinVec, vandermonde_apply, mul_comm]
  have hdet : M.det ≠ 0 := by
    rw [hM, det_mul, det_diagonal]
    exact mul_ne_zero
      (det_vandermonde_ne_zero_iff.mpr (fun _ _ h => Fin.ext (Nat.cast_injective h)))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => ofReal_bin_ne _)
  obtain ⟨a, ha⟩ := vecMul_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)) x
  exact ⟨a, ha.symm.trans (vecMul_eq_sum ..)⟩

/-- Induct on ket vectors via spanning set. -/
@[elab_as_elim]
theorem spinVec_induction {motive : CV (n + 1) → Prop} (x : CV (n + 1))
    (spin : ∀ v, motive (spinVec n v))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (z : ℂ) x, motive x → motive (z • x)) : motive x := by
  have zero : motive 0 := by simpa only [zero_smul] using smul 0 _ (spin 0)
  obtain ⟨a, rfl⟩ := exists_sum_spinVec x
  exact Finset.sum_induction _ _ add zero (fun _ _ => smul _ _ (spin _))

private theorem ext_dot_affine {x y : CV (n + 1)}
    (h : ∀ z, spinVec n (arr2 1 z) ⬝ᵥ x = spinVec n (arr2 1 z) ⬝ᵥ y) : x = y := by
  have H (v : CV (n + 1)) : v ⬝ᵥ x = v ⬝ᵥ y := by
    obtain ⟨a, rfl⟩ := exists_sum_spinVec v
    simp only [sum_dotProduct, smul_dotProduct, h]
  funext i
  simpa using H (Pi.single i 1)

theorem ext_dot_spinVec {x y : CV (n + 1)}
    (h : ∀ v, spinVec n v ⬝ᵥ x = spinVec n v ⬝ᵥ y) : x = y :=
  ext_dot_affine fun _ => h _

theorem ext_star_dot_spinVec {x y : CV (n + 1)}
    (h : ∀ v, star (spinVec n v) ⬝ᵥ x = star (spinVec n v) ⬝ᵥ y) : x = y :=
  ext_dot_spinVec fun v => by simpa only [star_spinVec, star_star] using h (star v)

private theorem ext_affine {A B : Matrix α (Ix n) ℂ}
    (h : ∀ z, A *ᵥ spinVec n (arr2 1 z) = B *ᵥ spinVec n (arr2 1 z)) : A = B := by
  have row (i : α) : A i = B i :=
    ext_dot_affine fun z => (dotProduct_comm ..).trans <|
      (congrFun (h z) i).trans (dotProduct_comm ..)
  exact Matrix.ext fun i j => congrFun (row i) j

theorem ext_spinVec {A B : Matrix α (Ix n) ℂ}
    (h : ∀ v, A *ᵥ spinVec n v = B *ᵥ spinVec n v) : A = B :=
  ext_affine fun _ => h _

/-! ## Symmetric powers

By definition (coefficients of polynomials), `sym` acts as intended on
the affine coherent curve (v₀=1). The same then holds for **all**
coherent vectors: move the matrix across a dot product where its
transpose hits a general coherent. This avoids bivariate polynomials
and avoids limits with v₀ ↘ 0. -/

open Polynomial in
private theorem sym_affine (n : ℕ) (A : CM 2) (z : ℂ) :
    sym n A *ᵥ spinVec n (arr2 1 z) = spinVec n (A *ᵥ arr2 1 z) := by
  funext i
  let p (k : Fin 2) := C (A k 0) + C (A k 1) * X
  have pe (k) : (p k).eval z = (A *ᵥ arr2 1 z) k := by
    simp [p, mulVec, dotProduct, Fin.sum_univ_two]
  let P := (p 0) ^ (n - i.val) * (p 1) ^ i.val
  have hd : P.natDegree < n + 1 := by
    apply Nat.lt_succ_iff.mpr
    unfold P p
    compute_degree!
    omega
  have rhs : spinVec n (A *ᵥ arr2 1 z) i = bin n i * P.eval z := by
    simp only [P, eval_mul, eval_pow, pe, spinVec, mul_assoc]
  rw [rhs, eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  unfold mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ / (bin n j : ℂ) * P.coeff j.val * (spinVec _ _ j) = _
  simp only [spinVec, arr2_0, arr2_1, one_pow, mul_one]
  rw [mul_mul_mul_comm, div_mul_cancel₀ _ (ofReal_bin_ne j)]

private theorem transpose_sym_spinVec (n : ℕ) (A : CM 2) (v : CV 2) :
    (sym n A)ᵀ *ᵥ spinVec n v = spinVec n (Aᵀ *ᵥ v) :=
  ext_dot_affine fun _ => by
    rw [dotProduct_transpose_mulVec, sym_affine, dot_spinVec, dot_spinVec,
      dotProduct_transpose_mulVec]

theorem sym_transpose (n : ℕ) (A : CM 2) : sym n Aᵀ = (sym n A)ᵀ :=
  ext_affine fun _ => by rw [transpose_sym_spinVec, sym_affine]

/-- Symmetric power on coherent vectors. -/
theorem sym_mulVec_spinVec (n : ℕ) (A : CM 2) (v : CV 2) :
    sym n A *ᵥ spinVec n v = spinVec n (A *ᵥ v) := by
  simpa only [← sym_transpose, transpose_transpose] using transpose_sym_spinVec n Aᵀ v

theorem sym_one (n : ℕ) : sym n 1 = 1 :=
  ext_spinVec fun _ => by rw [sym_mulVec_spinVec, one_mulVec, one_mulVec]

theorem sym_mul (n : ℕ) (A B : CM 2) : sym n (A * B) = sym n A * sym n B :=
  ext_spinVec fun _ => by
    simp only [← mulVec_mulVec, sym_mulVec_spinVec]

theorem sym_conjTranspose (n : ℕ) (A : CM 2) : sym n Aᴴ = (sym n A)ᴴ :=
  ext_spinVec fun v => ext_star_dot_spinVec fun w => by
    rw [sym_mulVec_spinVec, star_dot_spinVec, dotProduct_mulVec, ← star_mulVec,
      dotProduct_mulVec, ← star_mulVec, sym_mulVec_spinVec, star_dot_spinVec]

theorem sym_conj (n : ℕ) (A : CM 2) :
    sym n (A.map (conj : ℂ → ℂ)) = (sym n A).map (conj : ℂ → ℂ) :=
  show sym n Aᴴᵀ = _ from (sym_transpose ..).trans <|
    congrArg _ (sym_conjTranspose n A)

theorem sym_smul (n : ℕ) (z : ℂ) (A : CM 2) :
    sym n (z • A) = z ^ n • sym n A :=
  ext_spinVec fun _ => by
    simp only [sym_mulVec_spinVec, smul_mulVec, spinVec_smul]

theorem sym_diagonal (n : ℕ) (v : CV 2) :
    sym n (diagonal v) =
      diagonal (fun i => v 0 ^ (n - i.val) * v 1 ^ i.val) :=
  ext_spinVec fun _ => by
    rw [sym_mulVec_spinVec]
    funext i
    simp only [mulVec_diagonal, spinVec, mul_pow]
    ac_rfl

theorem sym_zero_degree (A : CM 2) : sym 0 A = 1 :=
  ext_spinVec fun _ => by
    rw [sym_mulVec_spinVec, one_mulVec]
    funext i
    rw [show i = 0 by omega, spinVec_apply_zero, spinVec_apply_zero, pow_zero, pow_zero]

theorem sym_one_degree (A : CM 2) : sym 1 A = A :=
  ext_spinVec fun _ => by rw [sym_mulVec_spinVec, spinVec_one, spinVec_one]

theorem sym_col_zero (n : ℕ) (A : CM 2) (i : Ix n) :
    sym n A i 0 = (bin n i : ℂ) * A 0 0 ^ (n - i.val) * A 1 0 ^ i.val := by
  have h := sym_mulVec_spinVec n A (Pi.single 0 1)
  rw [spinVec_north, mulVec_single_one, mulVec_single_one] at h
  exact congrFun h i

theorem sym_col_last (n : ℕ) (A : CM 2) (i : Ix n) :
    sym n A i (Fin.last n) = (bin n i : ℂ) * A 0 1 ^ (n - i.val) * A 1 1 ^ i.val := by
  have h := sym_mulVec_spinVec n A (Pi.single 1 1)
  rw [spinVec_south, mulVec_single_one, mulVec_single_one] at h
  exact congrFun h i

/-! ## Quaternion algebra -/

open Complex (I)

/-- Extensionality without introducing Fin literals as constructors. -/
theorem ext2 {x y : Fin 2 → α} (h : x 0 = y 0) (h' : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h
  · exact h'

theorem mat2_ext {A B : CM 2} (h₁ : A 0 0 = B 0 0) (h₂ : A 0 1 = B 0 1)
    (h₃ : A 1 0 = B 1 0) (h₄ : A 1 1 = B 1 1) : A = B :=
  ext2 (x := A) (y := B) (ext2 h₁ h₂) (ext2 h₃ h₄)

section
variable (a b c d x y z w : ℂ)

theorem mat2_00 : mat2 a b c d 0 0 = a := rfl
theorem mat2_01 : mat2 a b c d 0 1 = b := rfl
theorem mat2_10 : mat2 a b c d 1 0 = c := rfl
theorem mat2_11 : mat2 a b c d 1 1 = d := rfl

theorem mat2_add :
    mat2 a b c d + mat2 x y z w = mat2 (a + x) (b + y) (c + z) (d + w) :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_sub :
    mat2 a b c d - mat2 x y z w = mat2 (a - x) (b - y) (c - z) (d - w) :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_smul :
    x • mat2 a b c d = mat2 (x * a) (x * b) (x * c) (x * d) :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_neg : -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_one : mat2 1 0 0 1 = 1 :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_transpose : (mat2 a b c d)ᵀ = mat2 a c b d :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_conjTranspose :
    (mat2 a b c d)ᴴ = mat2 (conj a) (conj c) (conj b) (conj d) :=
  mat2_ext rfl rfl rfl rfl

theorem mat2_mul :
    mat2 a b c d * mat2 x y z w =
    mat2 (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) := by
  apply mat2_ext <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

theorem mat2_mulVec (v : CV 2) :
    mat2 a b c d *ᵥ v = arr2 (a * v 0 + b * v 1) (c * v 0 + d * v 1) := by
  apply ext2 <;> rw [mulVec, dotProduct, Fin.sum_univ_two] <;> rfl

theorem mat2_det : (mat2 a b c d).det = a * d - b * c :=
  Matrix.det_fin_two _

private theorem mat2_congr {a b c d x y z w : ℂ}
    (h₁ : a = x) (h₂ : b = y) (h₃ : c = z) (h₄ : d = w) :
    mat2 a b c d = mat2 x y z w :=
  mat2_ext h₁ h₂ h₃ h₄

end

theorem psigma_eq (v : V 3) :
    psigma v = mat2 (v 0) ⟨v 1, -v 2⟩ ⟨v 1, v 2⟩ (-(v 0 : ℂ)) := by
  simp only [psigma, Fin.sum_univ_three, pauli, arr3_0, arr3_1, arr3_2,
    mat2_smul, mat2_add, mul_one, mul_zero, add_zero, zero_add, mul_neg]
  apply mat2_congr
  · rfl
  · solve_complex
  · solve_complex
  · rfl

theorem qmat_eq (q : V 4) :
    qmat q = mat2 ⟨reQ q, -imQ q 0⟩ ⟨-imQ q 2, -imQ q 1⟩
      ⟨imQ q 2, -imQ q 1⟩ ⟨reQ q, imQ q 0⟩ := by
  rw [qmat, psigma_eq, ← mat2_one, mat2_smul, mat2_smul, mat2_sub]
  simp only [mul_zero, mul_one]
  apply mat2_congr <;> solve_complex

theorem qmat_oneQ : qmat oneQ = 1 := by
  rw [qmat_eq, oneQ, reQ_packQ, imQ_packQ, ← mat2_one]
  simp only [Pi.zero_apply, neg_zero]
  rfl

theorem qmat_conjQ (q : V 4) : qmat (conjQ q) = (qmat q)ᴴ := by
  simp only [qmat_eq, conjQ, reQ_packQ, imQ_packQ, Pi.neg_apply, mat2_conjTranspose]
  rw [neg_neg (imQ q 2)]
  rfl

theorem qmat_mulQ (p q : V 4) : qmat (mulQ p q) = qmat p * qmat q := by
  simp only [qmat_eq, mulQ_im, mulQ_re, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross3, arr3_0, arr3_1, arr3_2, dotProduct, Fin.sum_univ_three, mat2_mul]
  apply mat2_congr <;> solve_complex

theorem qmat_add (p q : V 4) : qmat (p + q) = qmat p + qmat q := by
  simp only [qmat_eq, mat2_add, imQ, reQ, Pi.add_apply, neg_add]
  rfl

theorem qmat_neg (p : V 4) : qmat (-p) = -qmat p := by
  rw [qmat_eq, qmat_eq, mat2_neg]
  rfl

theorem qmat_smul (t : ℝ) (q : V 4) : qmat (t • q) = (t : ℂ) • qmat q := by
  simp only [qmat_eq, mat2_smul, reQ, imQ, Pi.smul_apply, smul_eq_mul]
  apply mat2_congr <;> solve_complex

theorem det_qmat (q : V 4) : (qmat q).det = (q ⬝ᵥ q : ℝ) := by
  rw [qmat_eq, mat2_det, dot_Q, dotProduct, Fin.sum_univ_three]
  solve_complex

/-! ## Conjugation -/

theorem eps_mul_eps : eps * eps = -(1 : CM 2) := by
  rw [eps, mat2_mul, ← mat2_one, mat2_neg]
  simp

theorem transpose_eps : epsᵀ = -eps := by
  rw [eps, mat2_transpose, mat2_neg, neg_zero, neg_neg]

theorem eps_mul_transpose : eps * epsᵀ = 1 := by
  rw [transpose_eps, Matrix.mul_neg, eps_mul_eps, neg_neg]

theorem transpose_mul_eps : epsᵀ * eps = 1 := by
  rw [transpose_eps, Matrix.neg_mul, eps_mul_eps, neg_neg]

theorem eps_mulVec (v : CV 2) : eps *ᵥ v = arr2 (v 1) (-v 0) := by
  rw [eps, mat2_mulVec]
  simp

theorem conj_qmat (q : V 4) :
    (qmat q).map (conj : ℂ → ℂ) = eps * qmat q * epsᵀ := by
  change (qmat q)ᴴᵀ = _
  rw [qmat_eq, mat2_conjTranspose, mat2_transpose, eps,
    mat2_transpose, mat2_mul, mat2_mul]
  simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    neg_mul, mul_neg, neg_neg]
  apply mat2_congr <;> solve_complex

theorem spinVec_eps (n : ℕ) (v : CV 2) (i : Ix n) :
    spinVec n (eps *ᵥ v) i = (-1) ^ i.val * spinVec n v i.rev := by
  have hr : i.rev.val = n - i.val := by rw [Fin.val_rev]; omega
  unfold spinVec
  rw [eps_mulVec, bin_rev, hr, Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt),
    arr2_0, arr2_1, neg_pow]
  ring

theorem sym_eps_mulVec (n : ℕ) (x : CV (n + 1)) (i : Ix n) :
    (sym n eps *ᵥ x) i = (-1) ^ i.val * x i.rev := by
  induction x using spinVec_induction with
  | spin => rw [sym_mulVec_spinVec, spinVec_eps]
  | add x y hx hy => rw [mulVec_add, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
  | smul z x hx =>
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, hx, mul_smul_comm]

theorem sym_eps_mul (n : ℕ) (A : Matrix (Ix n) α ℂ) (i : Ix n) (j : α) :
    (sym n eps * A) i j = (-1) ^ i.val * A i.rev j :=
  sym_eps_mulVec n (A.col j) i

theorem mul_sym_eps_transpose (n : ℕ) (A : Matrix α (Ix n) ℂ) (i : α) (j : Ix n) :
    (A * (sym n eps)ᵀ) i j = (-1) ^ j.val * A i j.rev := by
  change (A * (sym n eps)ᵀ)ᵀ j i = _
  rw [transpose_mul, transpose_transpose, sym_eps_mul, transpose_apply]

theorem conj_sym_qmat (n : ℕ) (q : V 4) (i j : Ix n) :
    conj (sym n (qmat q) i j) =
      (-1) ^ (i.val + j.val) * sym n (qmat q) i.rev j.rev := by
  change ((sym n (qmat q)).map (conj : ℂ → ℂ)) i j = _
  rw [← sym_conj, conj_qmat, sym_mul, sym_mul, sym_transpose,
    mul_sym_eps_transpose, sym_eps_mul, pow_add, mul_left_comm, mul_assoc]

end Spin

/-! ## Spin matrices on S³ -/

namespace S3

open Spin

theorem spin_one (n : ℕ) : spin n 1 = 1 := by
  rw [spin, val_one, qmat_oneQ, sym_one]

theorem spin_mul (n : ℕ) (p q : S3) :
    spin n (p * q) = spin n p * spin n q := by
  unfold spin
  rw [val_mul, qmat_mulQ, sym_mul]

theorem spin_inv (n : ℕ) (q : S3) :
    spin n q⁻¹ = (spin n q)ᴴ := by
  unfold spin
  rw [val_inv, qmat_conjQ, sym_conjTranspose]

theorem spin_inv_apply (n : ℕ) (q : S3) (i j : Ix n) :
    spin n q⁻¹ i j = conj (spin n q j i) := by rw [spin_inv]; rfl

theorem spin_unitary (n : ℕ) (q : S3) : (spin n q)ᴴ * spin n q = 1 := by
  rw [← spin_inv, ← spin_mul, inv_mul_cancel, spin_one]

theorem spin_unitary' (n : ℕ) (q : S3) : spin n q * (spin n q)ᴴ = 1 := by
  rw [← spin_inv, ← spin_mul, mul_inv_cancel, spin_one]

theorem spin_neg (n : ℕ) (q : S3) :
    spin n (-q) = ((-1 : ℂ) ^ n) • spin n q := by
  change sym n (qmat (-q.1)) = _
  rw [spin, qmat_neg, ← neg_one_smul ℂ, sym_smul]

theorem spin_zero_degree (q : S3) : spin 0 q = 1 :=
  sym_zero_degree _

theorem spin_one_degree (q : S3) : spin 1 q = qmat q.1 :=
  sym_one_degree _

theorem conj_spin (n : ℕ) (q : S3) (i j : Ix n) :
    conj (spin n q i j) =
      (-1) ^ (i.val + j.val) * spin n q i.rev j.rev :=
  conj_sym_qmat ..

theorem spin_mulVec_spinVec (n : ℕ) (q : S3) (v : CV 2) :
    spin n q *ᵥ spinVec n v = spinVec n (qmat q.1 *ᵥ v) :=
  sym_mulVec_spinVec ..

theorem spin_col_zero (n : ℕ) (q : S3) (i : Ix n) :
    spin n q i 0 =
      (bin n i : ℂ) * qmat q.1 0 0 ^ (n - i.val) * qmat q.1 1 0 ^ i.val :=
  sym_col_zero ..

theorem spin_col_last (n : ℕ) (q : S3) (i : Ix n) :
    spin n q i (Fin.last n) =
      (bin n i : ℂ) * qmat q.1 0 1 ^ (n - i.val) * qmat q.1 1 1 ^ i.val :=
  sym_col_last ..

theorem spin_zero_zero (n : ℕ) (q : S3) :
    spin n q 0 0 = qmat q.1 0 0 ^ n := by simp [spin_col_zero, bin_zero]

theorem spin_last_zero (n : ℕ) (q : S3) :
    spin n q (Fin.last n) 0 = qmat q.1 1 0 ^ n := by simp [spin_col_zero, bin_last]

theorem spin_zero_last (n : ℕ) (q : S3) :
    spin n q 0 (Fin.last n) = qmat q.1 0 1 ^ n := by simp [spin_col_last, bin_zero]

theorem spin_last_last (n : ℕ) (q : S3) :
    spin n q (Fin.last n) (Fin.last n) = qmat q.1 1 1 ^ n := by
  simp [spin_col_last, bin_last]

theorem spin_col_norm_sq (n : ℕ) (q : S3) (j : Ix n) :
    ∑ i : Ix n, ‖spin n q i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one]
  change ((spin n q)ᴴ * spin n q) j j = 1
  rw [spin_unitary, Matrix.one_apply_eq]

theorem spin_row_norm_sq (n : ℕ) (q : S3) (i : Ix n) :
    ∑ j : Ix n, ‖spin n q i j‖ ^ 2 = 1 := by
  rw [← spin_col_norm_sq n q⁻¹ i]
  exact Finset.sum_congr rfl fun j _ => by rw [spin_inv_apply, Complex.norm_conj]

theorem norm_spin_le (n : ℕ) (q : S3) (i j : Ix n) : ‖spin n q i j‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← spin_col_norm_sq n q j]
  exact Finset.single_le_sum (f := fun k => ‖spin n q k j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem star_dot_spin_mulVec (n : ℕ) (q : S3) (x y : CV (n + 1)) :
    star (spin n q *ᵥ x) ⬝ᵥ (spin n q *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, spin_unitary, vecMul_one]

end S3

namespace Spin

variable {α β γ δ : Type*} {n : ℕ}

/-! ## Transitivity on spinors -/

/-- Quaternion with given first column. -/
def ofColumn (v : CV 2) : V 4 :=
  packQ (arr3 (-(v 0).im) (-(v 1).im) (v 1).re) (v 0).re

theorem qmat_ofColumn (v : CV 2) :
    qmat (ofColumn v) = mat2 (v 0) (-(conj (v 1))) (v 1) (conj (v 0)) := by
  rw [qmat_eq, ofColumn, imQ_packQ, reQ_packQ, arr3_0, arr3_1, arr3_2,
    neg_neg, neg_neg]
  apply mat2_congr
  · rfl
  · solve_complex
  · rfl
  · rfl

theorem qmat_ofColumn_col (v : CV 2) : (qmat (ofColumn v)).col 0 = v := by
  rw [qmat_ofColumn]
  exact ext2 rfl rfl

theorem ofColumn_qmat (p : V 4) : ofColumn ((qmat p).col 0) = p := by
  rw [ofColumn, qmat_eq]
  change packQ (arr3 (- -_) (- -_) _) _ = _
  rw [neg_neg, neg_neg]
  exact (congrArg₂ packQ (ext3 (g := imQ p) rfl rfl rfl) rfl).trans
    (packQ_imQ_reQ p)

theorem qmat_injective : Function.Injective qmat := by
  intro x y h
  rw [← ofColumn_qmat x, ← ofColumn_qmat y, h]

theorem dot_ofColumn (v : CV 2) :
    ((ofColumn v ⬝ᵥ ofColumn v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [← det_qmat, qmat_ofColumn, mat2_det, neg_mul, sub_neg_eq_add,
    mul_comm (v 0), dotProduct, Fin.sum_univ_two]
  rfl

theorem exists_qmat_col {v : CV 2} (h : star v ⬝ᵥ v = 1) :
    ∃ q : S3, (qmat q.1).col 0 = v :=
  ⟨⟨ofColumn v, Complex.ofReal_injective (by rw [dot_ofColumn, h, Complex.ofReal_one])⟩,
    qmat_ofColumn_col v⟩

private theorem qpolar (p : V 4) : ∃ (r : ℝ) (q : S3), p = r • q.1 := by
  by_cases hp : p = 0
  · exact ⟨0, 1, by rw [zero_smul, hp]⟩
  have h : 0 < p ⬝ᵥ p :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) <|
      Ne.symm (mt dotProduct_self_eq_zero.mp hp)
  let r := Real.sqrt (p ⬝ᵥ p)
  have hn : r ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have he : r ^ 2 = p ⬝ᵥ p := Real.sq_sqrt h.le
  have hq : (r⁻¹ • p) ⬝ᵥ (r⁻¹ • p) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two, inv_pow, he, inv_mul_cancel₀ h.ne']
  exact ⟨r, ⟨_, hq⟩, (smul_inv_smul₀ hn _).symm⟩

theorem exists_smul_qmat_col (v : CV 2) :
    ∃ (r : ℝ) (q : S3), v = (r : ℂ) • (qmat q.1).col 0 := by
  obtain ⟨r, q, h⟩ := qpolar (ofColumn v)
  refine ⟨r, q, ?_⟩
  rw [← qmat_ofColumn_col v, h, qmat_smul]
  rfl

/-- Every coherent vector is proportional to a rotate of the highest weight. -/
theorem spinVec_eq_orbit (n : ℕ) (v : CV 2) :
    ∃ (q : S3) (c : ℂ), spinVec n v = c • (S3.spin n q *ᵥ Pi.single 0 1) := by
  obtain ⟨r, q, h⟩ := exists_smul_qmat_col v
  exact ⟨q, (r : ℂ) ^ n, by
    rw [← spinVec_north n, S3.spin_mulVec_spinVec, h, spinVec_smul, mulVec_single_one]⟩

theorem ext_orbit {A B : Matrix α (Ix n) ℂ}
    (h : ∀ q : S3, A *ᵥ (S3.spin n q *ᵥ Pi.single 0 1) =
      B *ᵥ (S3.spin n q *ᵥ Pi.single 0 1)) : A = B := by
  refine ext_spinVec fun v => ?_
  obtain ⟨q, c, e⟩ := spinVec_eq_orbit n v
  rw [e, mulVec_smul, mulVec_smul, h]

/-! ## External tensor product, top injection -/

/-- Column vector Kronecker product. -/
def tensor (x : α → ℂ) (y : β → ℂ) : α × β → ℂ :=
  fun ab => x ab.1 * y ab.2

theorem tensor_smul (x : α → ℂ) (y : β → ℂ) (c d : ℂ) :
    tensor (c • x) (d • y) = (c * d) • tensor x y :=
  funext fun _ => mul_mul_mul_comm ..

theorem dot_tensor [Fintype α] [Fintype β]
    (x w : α → ℂ) (y z : β → ℂ) :
    tensor x y ⬝ᵥ tensor w z = (x ⬝ᵥ w) * (y ⬝ᵥ z) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_mul_mul_comm ..

theorem kronecker_mulVec_tensor [Fintype β] [Fintype δ]
    (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) (x : β → ℂ) (y : δ → ℂ) :
    (A ⊗ₖ B) *ᵥ tensor x y = tensor (A *ᵥ x) (B *ᵥ y) :=
  funext fun _ => dot_tensor _ _ _ _

theorem cup_mulVec_spinVec (m n : ℕ) (v : CV 2) :
    cup m n *ᵥ spinVec (n + m) v = tensor (spinVec m v) (spinVec n v) := by
  funext ij
  obtain ⟨i, j⟩ := ij
  let k : Ix (n + m) := ⟨i.val + j.val, by omega⟩
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp only [cup, of_apply, ite_eq_left (show i.val + j.val = k.val from rfl),
      Complex.ofReal_div, Complex.ofReal_mul, spinVec, tensor]
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (ofReal_bin_ne k),
      show k.val = i.val + j.val from rfl,
      show n + m - (i.val + j.val) = (m - i.val) + (n - j.val) by omega, pow_add, pow_add]
    ac_rfl
  · intro l _ hl
    beta_reduce
    rw [cup, of_apply, ite_eq_right, zero_mul]
    exact fun e => hl (Fin.ext e.symm)

theorem cup_conjTranspose (m n : ℕ) : (cup m n)ᴴ = (cup m n)ᵀ := by
  ext i j : 2
  simp only [conjTranspose_apply, transpose_apply, cup, of_apply]
  split
  · exact Complex.conj_ofReal _
  · exact star_zero _

/-- Orthogonality of Clebsch–Gordan coefficients, by coherents
(equivalently the Vandermonde identity). -/
theorem cup_isometry (m n : ℕ) : (cup m n)ᴴ * cup m n = 1 :=
  ext_spinVec fun v => ext_dot_spinVec fun w => by
    rw [cup_conjTranspose, ← mulVec_mulVec, one_mulVec, dotProduct_mulVec,
      vecMul_transpose, cup_mulVec_spinVec, cup_mulVec_spinVec, dot_tensor,
      dot_spinVec, dot_spinVec, dot_spinVec, pow_add, mul_comm]

theorem cup_sym (m n : ℕ) (A : CM 2) :
    cup m n * sym (n + m) A = (sym m A ⊗ₖ sym n A) * cup m n :=
  ext_spinVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, sym_mulVec_spinVec,
      cup_mulVec_spinVec, cup_mulVec_spinVec, kronecker_mulVec_tensor,
      sym_mulVec_spinVec, sym_mulVec_spinVec]

theorem cup_spin (m n : ℕ) (q : S3) :
    cup m n * S3.spin (n + m) q = (S3.spin m q ⊗ₖ S3.spin n q) * cup m n :=
  cup_sym ..

theorem cup_zero_zero (m n : ℕ) : cup m n (0, 0) 0 = 1 := by simp [cup, bin_zero]

theorem cup_mulVec_north (m n : ℕ) :
    cup m n *ᵥ Pi.single 0 1 = Pi.single (0, 0) 1 := by
  rw [← spinVec_north (n + m), cup_mulVec_spinVec, spinVec_north, spinVec_north]
  funext ij
  obtain ⟨i, j⟩ := ij
  simp [tensor, Pi.single_apply, ← ite_and, and_comm]

/-! ## Pauli / null vectors -/

open Complex (I)

theorem psigma_add (u v : V 3) : psigma (u + v) = psigma u + psigma v := by
  simp only [psigma, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem psigma_smul (a : ℝ) (v : V 3) :
    psigma (a • v) = (a : ℂ) • psigma v := by
  simp only [psigma, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

theorem psigma_single (i : Fin 3) : psigma (Pi.single i 1) = pauli i := by
  rw [psigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same, Complex.ofReal_one, one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, Complex.ofReal_zero, zero_smul]

theorem psigma_trace (v : V 3) : (psigma v).trace = 0 := by
  rw [psigma_eq, trace_fin_two, mat2_00, mat2_11, add_neg_cancel]

theorem psigma_conjTranspose (v : V 3) : (psigma v)ᴴ = psigma v := by
  rw [psigma_eq, mat2_conjTranspose, Complex.conj_ofReal, map_neg, Complex.conj_ofReal]
  apply mat2_congr
  · rfl
  · rfl
  · solve_complex
  · rfl

theorem qmat_axis (v : V 3) : qmat (packQ v 0) = (-I) • psigma v := by
  rw [qmat, reQ_packQ, imQ_packQ, Complex.ofReal_zero, zero_smul, zero_sub, neg_smul]

theorem psigma_mul (u v : V 3) :
    psigma u * psigma v =
      ((u ⬝ᵥ v : ℝ) : ℂ) • (1 : CM 2) + I • psigma (cross3 u v) := by
  have h := qmat_mulQ (packQ u 0) (packQ v 0)
  rw [qmat_axis, qmat_axis, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, qmat, mulQ_im, mulQ_re,
    reQ_packQ, reQ_packQ, imQ_packQ, imQ_packQ, zero_smul, zero_smul, zero_add, zero_add,
    zero_mul, zero_sub, Complex.ofReal_neg, neg_smul, ← neg_add'] at h
  exact neg_injective h.symm

theorem slash_conjTranspose (x : V 4) : (slash x)ᴴ = slash x := by
  rw [slash, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, psigma_conjTranspose]

theorem slash_eq (x : V 4) :
    slash x = mat2 ((x 0 + x 1 : ℝ) : ℂ) ⟨x 2, -x 3⟩ ⟨x 2, x 3⟩
      ((x 0 - x 1 : ℝ) : ℂ) := by
  rw [slash, psigma_eq, ← mat2_one, mat2_smul, mat2_add, mul_one, mul_zero,
    zero_add, zero_add, Complex.ofReal_add, Complex.ofReal_sub, sub_eq_add_neg]
  rfl

theorem det_slash (x : V 4) :
    (slash x).det = ((x 0 ^ 2 - space x ⬝ᵥ space x : ℝ) : ℂ) := by
  rw [slash_eq, mat2_det, dotProduct, Fin.sum_univ_three]
  rw [show space x 0 = x 1 from rfl, show space x 1 = x 2 from rfl,
    show space x 2 = x 3 from rfl]
  solve_complex

theorem slash_injective : Function.Injective slash := by
  intro x y h
  rw [slash_eq, slash_eq] at h
  have h₀ : x 0 + x 1 = y 0 + y 1 := congrArg (fun A : CM 2 => (A 0 0).re) h
  have h₁ : x 0 - x 1 = y 0 - y 1 := congrArg (fun A : CM 2 => (A 1 1).re) h
  have hx₀ : x 0 = y 0 := by rarith [h₀, h₁]
  have hx₁ : x 1 = y 1 := by rarith [h₀, h₁]
  funext i
  fin_cases i
  · exact hx₀
  · exact hx₁
  · exact congrArg (fun A : CM 2 => (A 1 0).re) h
  · exact congrArg (fun A : CM 2 => (A 1 0).im) h

theorem slash_nullVec (z : CV 2) :
    slash (nullVec z) = vecMulVec z (star z) := by
  rw [slash_eq]
  simp only [nullVec, arr4_0, arr4_1, arr4_2, arr4_3, Complex.normSq_apply]
  apply mat2_ext <;>
    simp only [mat2_00, mat2_01, mat2_10, mat2_11, vecMulVec_apply, Pi.star_apply,
      Complex.star_def] <;> solve_complex

theorem slash_trace (x : V 4) : (slash x).trace = 2 * (x 0 : ℂ) := by
  rw [slash, trace_add, psigma_trace, trace_smul, trace_one, Fintype.card_fin,
    add_zero, smul_eq_mul, Nat.cast_ofNat, mul_comm]

theorem nullVec_time (z : CV 2) : 2 * (nullVec z 0 : ℂ) = star z ⬝ᵥ z := by
  rw [← slash_trace, slash_nullVec, trace_vecMulVec, dotProduct_comm]

theorem nullVec_null (z : CV 2) :
    nullVec z 0 ^ 2 = space (nullVec z) ⬝ᵥ space (nullVec z) := by
  apply sub_eq_zero.mp
  apply Complex.ofReal_injective
  rw [← det_slash, slash_nullVec, Complex.ofReal_zero, det_fin_two]
  simp only [vecMulVec_apply]
  exact sub_eq_zero.mpr (by ac_rfl)

theorem trace_dual_mul_slash (x p : V 4) :
    (dual x * slash p).trace =
      ((2 * (-x 0 * p 0 + space x ⬝ᵥ space p) : ℝ) : ℂ) := by
  rw [dual, add_mul, smul_mul_assoc, one_mul, trace_add, trace_smul, slash_trace,
    slash, mul_add, mul_smul_comm, mul_one, psigma_mul, trace_add, trace_add]
  simp only [trace_smul, psigma_trace, mul_zero, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_ofNat, add_zero, zero_add]
  rw [mul_add]
  ac_rfl

theorem dot_dual_mulVec (x : V 4) (z : CV 2) :
    star z ⬝ᵥ dual x *ᵥ z =
      ((2 * (-x 0 * nullVec z 0 + space x ⬝ᵥ space (nullVec z)) : ℝ) : ℂ) := by
  rw [← trace_dual_mul_slash, slash_nullVec, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]

theorem psigma_nullVec (z : CV 2) :
    psigma (space (nullVec z)) *ᵥ z = (nullVec z 0 : ℂ) • z := by
  have h := congrArg (· *ᵥ z) (slash_nullVec z)
  beta_reduce at h
  rw [slash, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, ← nullVec_time, two_mul, add_smul] at h
  exact add_left_cancel h

/-! ## Polarization frames -/

theorem spinOne_eq (z : CV 2) :
    spinOne z = arr3 (-2 * z 0 * z 1) (z 0 ^ 2 - z 1 ^ 2)
      (I * (z 0 ^ 2 + z 1 ^ 2)) := by
  apply ext3
  all_goals
    simp only [spinOne, pauli, arr3_0, arr3_1, arr3_2, ← mulVec_mulVec, eps_mulVec,
      mat2_mulVec, arr2_0, arr2_1, dotProduct, Fin.sum_univ_two,
      zero_mul, one_mul, add_zero, zero_add, neg_mul, neg_neg]
    ring

theorem spinOne_null (z : CV 2) : spinOne z ⬝ᵥ spinOne z = 0 := by
  rw [spinOne_eq, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2,
    mul_mul_mul_comm I, Complex.I_mul_I]
  ring

theorem isSTF_pol (z : CV 2) : IsSTF (pol z) :=
  ⟨Matrix.ext fun _ _ => mul_comm _ _, spinOne_null z⟩

theorem dot_eps_mulVec (z : CV 2) : z ⬝ᵥ eps *ᵥ z = 0 := by
  rw [eps_mulVec, dotProduct, Fin.sum_univ_two, arr2_0, arr2_1, mul_neg,
    mul_comm, add_neg_cancel]

theorem dot_spinOne (v : V 3) (z : CV 2) :
    (fun i => (v i : ℂ)) ⬝ᵥ spinOne z = z ⬝ᵥ eps *ᵥ (psigma v *ᵥ z) := by
  rw [psigma, sum_mulVec, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [smul_mulVec, mulVec_smul, dotProduct_smul, spinOne, mulVec_mulVec, smul_eq_mul]

theorem spinOne_transverse (z : CV 2) :
    (fun i => ((space (nullVec z) i : ℝ) : ℂ)) ⬝ᵥ spinOne z = 0 := by
  rw [dot_spinOne, psigma_nullVec, mulVec_smul, dotProduct_smul,
    dot_eps_mulVec, smul_zero]

private theorem axis_cross_dot (v : V 3) (w : CV 3) (i : Fin 3) :
    cross3 (fun j => (v j : ℂ)) w i =
      (fun j => ((cross3 (Pi.single i 1) v j : ℝ) : ℂ)) ⬝ᵥ w := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;>
    simp [cross3, dotProduct, Fin.sum_univ_three, sub_eq_add_neg, add_comm]

/-- Positive helicity. -/
theorem spinOne_cross (z : CV 2) :
    I • cross3 (fun i => ((space (nullVec z) i : ℝ) : ℂ)) (spinOne z) =
      (nullVec z 0 : ℂ) • spinOne z := by
  funext i
  have h := psigma_mul (Pi.single i 1) (space (nullVec z))
  rw [psigma_single] at h
  replace h := (eq_sub_iff_add_eq'.mpr h.symm)
  rw [Pi.smul_apply, axis_cross_dot, dot_spinOne, ← dotProduct_smul,
    ← mulVec_smul, ← smul_mulVec, h, sub_mulVec, smul_mulVec, one_mulVec,
    mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, dot_eps_mulVec,
    smul_zero, sub_zero, ← mulVec_mulVec, psigma_nullVec, mulVec_smul,
    mulVec_smul, dotProduct_smul, mulVec_mulVec]
  rfl

theorem star_dot_spinOne (z w : CV 2) :
    star (spinOne z) ⬝ᵥ spinOne w = 2 * (star z ⬝ᵥ w) ^ 2 := by
  simp only [spinOne_eq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Pi.star_apply,
    arr3_0, arr3_1, arr3_2, Complex.star_def, map_mul, map_neg, map_ofNat,
    map_sub, map_pow, map_add, Complex.conj_I]
  rw [mul_mul_mul_comm (-I), neg_mul I I, Complex.I_mul_I, neg_neg]
  ring

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

private theorem sqrt_two_sq : sqrtTwo ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

theorem spinVec_two (z : CV 2) :
    spinVec 2 z = arr3 (z 0 ^ 2) (sqrtTwo * z 0 * z 1) (z 1 ^ 2) := by
  apply ext3
  · exact spinVec_apply_zero ..
  · rw [spinVec, arr3_1]
    change _ * _ ^ 1 * _ ^ 1 = _
    rw [pow_one, pow_one, bin, Fin.val_one, Nat.choose_one_right, Nat.cast_ofNat]
  · exact spinVec_apply_last ..

/-- Coherent realization of the spin-one polarization. -/
theorem dipole_mulVec_spinVec (z : CV 2) :
    dipole *ᵥ spinVec 2 z = sqrtTwo⁻¹ • spinOne z := by
  rw [spinOne_eq, spinVec_two, dipole]
  apply ext3
  all_goals
    simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, arr3_0, arr3_1,
      arr3_2, zero_mul, zero_add, add_zero, Pi.smul_apply, smul_eq_mul]
  · rw [← mul_assoc _ _ (z 1), ← mul_assoc _ _ (z 0)]
    have h : sqrtTwo ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h' : sqrtTwo⁻¹ * (-2) = -sqrtTwo := by
      rw [← sqrt_two_sq, mul_neg, sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    rw [← mul_assoc, ← mul_assoc, h', neg_one_mul]
  · rw [mul_sub, neg_mul, sub_eq_add_neg]
  · ring

theorem dipole_unitary : dipoleᴴ * dipole = 1 := by
  refine ext_spinVec (n := 2) fun w => ext_star_dot_spinVec fun z => ?_
  rw [← mulVec_mulVec, one_mulVec, dotProduct_mulVec, ← star_mulVec, star_dot_spinVec,
    dipole_mulVec_spinVec, dipole_mulVec_spinVec, star_smul, smul_dotProduct,
    dotProduct_smul, star_dot_spinOne, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    smul_smul, ← sq, inv_pow, sqrt_two_sq, smul_eq_mul, inv_mul_cancel_left₀]
  norm_num

theorem dipole_unitary' : dipole * dipoleᴴ = 1 :=
  mul_eq_one_comm.mpr dipole_unitary

theorem quadrupole_isometry : quadrupoleᴴ * quadrupole = 1 := by
  rw [quadrupole, conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (cup 2 2), ← mul_kronecker_mul,
    dipole_unitary, one_kronecker_one, Matrix.one_mul, cup_isometry]

theorem toSTF_spinVec (z : CV 2) :
    toSTF (spinVec 4 z) = (2 : ℂ)⁻¹ • pol z := by
  change toSTF (spinVec (2 + 2) z) = _
  rw [toSTF, quadrupole, ← mulVec_mulVec, cup_mulVec_spinVec,
    kronecker_mulVec_tensor, dipole_mulVec_spinVec, tensor_smul, ← sq, inv_pow,
    sqrt_two_sq]
  rfl

theorem ofSTF_toSTF (x : CV 5) : ofSTF (toSTF x) = x := by
  change quadrupoleᴴ *ᵥ (quadrupole *ᵥ x) = _
  rw [mulVec_mulVec, quadrupole_isometry, one_mulVec]

theorem toSTF_add (x y : CV 5) : toSTF (x + y) = toSTF x + toSTF y := by
  rw [toSTF, mulVec_add]; rfl

theorem toSTF_smul (a : ℂ) (x : CV 5) : toSTF (a • x) = a • toSTF x := by
  rw [toSTF, mulVec_smul]; rfl

theorem ofSTF_add (A B : CM 3) : ofSTF (A + B) = ofSTF A + ofSTF B := by
  unfold ofSTF
  rw [← mulVec_add]
  rfl

theorem ofSTF_smul (a : ℂ) (A : CM 3) : ofSTF (a • A) = a • ofSTF A := by
  unfold ofSTF
  rw [← mulVec_smul]
  rfl

theorem isSTF_toSTF (x : CV 5) : IsSTF (toSTF x) := by
  induction x using spinVec_induction (n := 4) with
  | spin v =>
    rw [toSTF_spinVec]
    exact (isSTF_pol v).smul _
  | add x y hx hy =>
    rw [toSTF_add]
    exact hx.add hy
  | smul a x hx =>
    rw [toSTF_smul]
    exact hx.smul _

-- Five entries separate STF matrices.

private def slots (i : Fin 5) : Fin 3 × Fin 3 :=
  if i = 0 then (0, 0) else if i = 1 then (1, 1)
  else if i = 2 then (0, 1) else if i = 3 then (0, 2) else (1, 2)

private theorem slots_inj {A B : CM 3} (hA : IsSTF A) (hB : IsSTF B)
    (h : ∀ i, A (slots i).1 (slots i).2 = B (slots i).1 (slots i).2) : A = B := by
  have a := hA.trace
  have b := hB.trace
  rw [trace_fin_three] at a b
  apply ext3 (f := A) (g := B)
  · exact ext3 (h 0) (h 2) (h 3)
  · apply ext3
    · rw [hA.symm, hB.symm]
      exact h 2
    · exact h 1
    · exact h 4
  · apply ext3
    · rw [hA.symm, hB.symm]
      exact h 3
    · rw [hA.symm, hB.symm]
      exact h 4
    · rw [show A 0 0 = B 0 0 from h 0, show A 1 1 = B 1 1 from h 1] at a
      exact add_left_cancel (a.trans b.symm)

theorem toSTF_ofSTF {A : CM 3} (h : IsSTF A) : toSTF (ofSTF A) = A := by
  -- Restricting output to the five slots gives an injective square matrix.
  let P : CM 5 := of fun i => quadrupole (slots i)
  have inj : Function.Injective P.mulVec := by
    intro x y he
    have : toSTF x = toSTF y := slots_inj (isSTF_toSTF _) (isSTF_toSTF _)
      (fun i => congrFun he i)
    rw [← ofSTF_toSTF x, ← ofSTF_toSTF y, this]
  have sur : Function.Surjective P.mulVec :=
    mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp inj)
  obtain ⟨x, hx⟩ := sur (fun i => A (slots i).1 (slots i).2)
  have : toSTF x = A := slots_inj (isSTF_toSTF _) h (fun i => congrFun hx i)
  rw [← this, ofSTF_toSTF]

theorem trace_toSTF (x : CV 5) (A : CM 3) :
    ((toSTF x)ᴴ * A).trace = star x ⬝ᵥ ofSTF A := by
  rw [ofSTF, dotProduct_mulVec, ← star_mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  rfl

theorem trace_toSTF_toSTF (x y : CV 5) :
    ((toSTF x)ᴴ * toSTF y).trace = star x ⬝ᵥ y := by
  rw [trace_toSTF, ofSTF_toSTF]

theorem trace_pol_pol (z w : CV 2) :
    ((pol z)ᴴ * pol w).trace = 4 * (star z ⬝ᵥ w) ^ 4 := by
  have p (z) : pol z = (2 : ℂ) • toSTF (spinVec 4 z) := by
    rw [toSTF_spinVec, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [p, p w, conjTranspose_smul, Complex.star_def, map_ofNat,
    smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul,
    trace_toSTF_toSTF, star_dot_spinVec, smul_eq_mul]
  norm_num

/-! ## Real oscillator coordinates -/

theorem asSpin_asReal (z : CV 2) : asSpin (asReal z) = z := ext2 rfl rfl

theorem asReal_asSpin (x : V 4) : asReal (asSpin x) = x := by
  funext i
  fin_cases i <;> rfl

theorem asSpin_injective : Function.Injective asSpin :=
  Function.LeftInverse.injective asReal_asSpin

theorem asSpin_add (x y : V 4) :
    asSpin (x + y) = asSpin x + asSpin y := ext2 rfl rfl

theorem asSpin_smul (t : ℝ) (x : V 4) :
    asSpin (t • x) = t • asSpin x := by
  apply ext2 <;>
    simp only [asSpin, arr2_0, arr2_1, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul']

/-- Identification of real column variables with complex two-spinor. -/
def asSpinCLE : V 4 ≃L[ℝ] CV 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := asSpin
    invFun := asReal
    left_inv := asReal_asSpin
    right_inv := asSpin_asReal
    map_add' := asSpin_add
    map_smul' := asSpin_smul }

theorem asSpinCLE_apply (x : V 4) : asSpinCLE x = asSpin x := rfl

theorem asSpinCLE_symm_apply (z : CV 2) : asSpinCLE.symm z = asReal z := rfl

theorem re_dot_asSpin (x y : V 4) :
    (star (asSpin x) ⬝ᵥ asSpin y).re = x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.star_apply, Complex.star_def,
    Complex.add_re, Complex.mul_re, asSpin, arr2_0, arr2_1, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  ac_rfl

theorem dot_asSpin_self (x : V 4) :
    star (asSpin x) ⬝ᵥ asSpin x = ((x ⬝ᵥ x : ℝ) : ℂ) := by
  refine Complex.ext (re_dot_asSpin ..) ?_
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.add_im, Complex.ofReal_im, zero_add]

theorem asSpin_phase (t : ℝ) (x : V 4) :
    asSpin (phase t x) = Complex.exp (I * t) • asSpin x :=
  asSpin_asReal _

theorem asSpin_flip (x : V 4) : asSpin (flip x) = star (asSpin x) := ext2 rfl rfl

theorem phase_zero (x : V 4) : phase 0 x = x := by
  rw [phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, asReal_asSpin]

theorem phase_add (s t : ℝ) (x : V 4) :
    phase (s + t) x = phase s (phase t x) := by
  apply asSpin_injective
  rw [asSpin_phase, asSpin_phase, asSpin_phase, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_smul]

theorem phase_pi (x : V 4) : phase Real.pi x = -x := by
  apply asSpin_injective
  rw [asSpin_phase, mul_comm, Complex.exp_pi_mul_I, neg_one_smul]
  exact (map_neg asSpinCLE x).symm

theorem phase_two_pi (x : V 4) : phase (2 * Real.pi) x = x := by
  rw [two_mul, phase_add, phase_pi, phase_pi, neg_neg]

theorem flip_flip (x : V 4) : flip (flip x) = x :=
  asSpin_injective (by rw [asSpin_flip, asSpin_flip, star_star])

theorem flip_phase (t : ℝ) (x : V 4) :
    flip (phase t x) = phase (-t) (flip x) := by
  apply asSpin_injective
  rw [asSpin_flip, asSpin_phase, asSpin_phase, asSpin_flip, star_smul, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
    neg_mul, mul_neg]

theorem phase_add_vec (t : ℝ) (x y : V 4) :
    phase t (x + y) = phase t x + phase t y :=
  asSpin_injective (by simp only [asSpin_phase, asSpin_add, smul_add])

theorem phase_smul (t a : ℝ) (x : V 4) : phase t (a • x) = a • phase t x :=
  asSpin_injective (by rw [asSpin_phase, asSpin_smul, asSpin_smul, asSpin_phase, smul_comm])

theorem flip_add (x y : V 4) : flip (x + y) = flip x + flip y :=
  asSpin_injective (by simp only [asSpin_flip, asSpin_add, star_add])

theorem flip_smul (a : ℝ) (x : V 4) : flip (a • x) = a • flip x :=
  asSpin_injective (by rw [asSpin_flip, asSpin_smul, asSpin_smul, asSpin_flip,
    star_smul, star_trivial])

private theorem conj_phase_mul (t : ℝ) :
    star (Complex.exp (I * t)) * Complex.exp (I * t) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

theorem dot_phase (t : ℝ) (x y : V 4) : phase t x ⬝ᵥ phase t y = x ⬝ᵥ y := by
  rw [← re_dot_asSpin, asSpin_phase, asSpin_phase, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, conj_phase_mul, one_smul, re_dot_asSpin]

theorem dot_flip (x y : V 4) : flip x ⬝ᵥ flip y = x ⬝ᵥ y := by
  rw [← re_dot_asSpin, asSpin_flip, asSpin_flip, star_star, dotProduct_comm,
    re_dot_asSpin, dotProduct_comm]

theorem nullVec_phase (t : ℝ) (x : V 4) :
    nullVec (asSpin (phase t x)) = nullVec (asSpin x) := by
  apply slash_injective
  rw [slash_nullVec, slash_nullVec, asSpin_phase, star_smul]
  ext i j : 2
  rw [vecMulVec_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm, mul_comm (Complex.exp _), conj_phase_mul, one_mul, vecMulVec_apply]

theorem spinOne_smul (a : ℂ) (z : CV 2) :
    spinOne (a • z) = a ^ 2 • spinOne z := by
  funext i
  rw [Pi.smul_apply, spinOne, spinOne, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, pow_two]

theorem pol_smul (a : ℂ) (z : CV 2) : pol (a • z) = a ^ 4 • pol z := by
  rw [pol, spinOne_smul]
  ext i j : 2
  rw [of_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm, ← pow_add]
  rfl

/-! ## Ambient smoothness -/

open scoped ContDiff Matrix.Norms.Elementwise

variable {k : ℕ∞ω}

private theorem contDiff_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (a : ℝ) x, f (a • x) = a • f x) : ContDiff ℝ k f :=
  let g : E →ₗ[ℝ] F := ⟨⟨f, ha⟩, hs⟩
  g.toContinuousLinearMap.contDiff

theorem contDiff_asSpin : ContDiff ℝ k asSpin := asSpinCLE.contDiff

theorem contDiff_asReal : ContDiff ℝ k asReal := asSpinCLE.symm.contDiff

theorem contDiff_flip : ContDiff ℝ k flip :=
  contDiff_linear flip_add flip_smul

theorem contDiff_qmat : ContDiff ℝ k qmat :=
  contDiff_linear qmat_add fun a q => qmat_smul a q

theorem contDiff_psigma : ContDiff ℝ k psigma :=
  contDiff_linear psigma_add fun a v => psigma_smul a v

theorem contDiff_toSTF : ContDiff ℝ k toSTF :=
  contDiff_linear toSTF_add fun a x => toSTF_smul a x

theorem contDiff_ofSTF : ContDiff ℝ k ofSTF :=
  contDiff_linear ofSTF_add fun a x => ofSTF_smul a x

theorem contDiff_spinVec (n : ℕ) : ContDiff ℝ k (spinVec n) := by
  have h (i : Fin 2) : ContDiff ℝ k (fun v : CV 2 => v i) :=
    contDiff_apply ℝ ℂ i
  exact contDiff_pi.mpr fun i => (contDiff_const.mul ((h 0).pow _)).mul ((h 1).pow _)

/-- Smooth dependence follows from coherent matrix elements. -/
theorem contDiff_sym_mulVec (n : ℕ) (x : CV (n + 1)) :
    ContDiff ℝ k (fun M => sym n M *ᵥ x) := by
  induction x using spinVec_induction with
  | spin v =>
    simp only [sym_mulVec_spinVec]
    have hv : ContDiff ℝ k (fun M : CM 2 => M *ᵥ v) :=
      contDiff_linear (fun _ _ => add_mulVec ..) (fun _ _ => smul_mulVec ..)
    exact (contDiff_spinVec n).comp hv
  | add x y hx hy =>
    simp only [mulVec_add]
    exact hx.add hy
  | smul a x hx =>
    simp only [mulVec_smul]
    exact hx.const_smul _

theorem contDiff_sym_apply (n : ℕ) (i j : Ix n) :
    ContDiff ℝ k (fun M => sym n M i j) := by
  have h := contDiff_sym_mulVec (k := k) n (Pi.single j 1)
  simp only [mulVec_single_one] at h
  exact contDiff_pi.mp h i

theorem contDiff_sym (n : ℕ) : ContDiff ℝ k (sym n) :=
  show ContDiff ℝ k (fun M i j => sym n M i j) from
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_sym_apply n i j

theorem contDiff_spinOne : ContDiff ℝ k spinOne := by
  have hp (z) : spinOne z = sqrtTwo • (dipole *ᵥ spinVec 2 z) := by
    have h : sqrtTwo ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [dipole_mulVec_spinVec, smul_inv_smul₀ h]
  have hd : ContDiff ℝ k (fun x => dipole *ᵥ x) :=
    contDiff_linear (fun _ _ => mulVec_add ..) (fun _ _ => mulVec_smul ..)
  rw [funext hp]
  exact (hd.comp (contDiff_spinVec _)).const_smul _

theorem contDiff_pol : ContDiff ℝ k pol :=
  show ContDiff ℝ k (fun z i j => pol z i j) from
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (contDiff_pi.mp contDiff_spinOne i).mul (contDiff_pi.mp contDiff_spinOne j)

theorem contDiff_sym_qmat (n : ℕ) :
    ContDiff ℝ k (fun p => sym n (qmat p)) :=
  (contDiff_sym n).comp contDiff_qmat

theorem contDiff_sym_qmat_apply (n : ℕ) (i j : Ix n) :
    ContDiff ℝ k (fun p => sym n (qmat p) i j) :=
  (contDiff_sym_apply n i j).comp contDiff_qmat

theorem contDiff_nullVec : ContDiff ℝ k nullVec := by
  have H (i : Fin 2) : ContDiff ℝ k (fun z : CV 2 => z i) := contDiff_apply ℝ ℂ i
  have hnorm : ContDiff ℝ k (fun z : ℂ => Complex.normSq z) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h (i : Fin 2) : ContDiff ℝ k (fun z : CV 2 => Complex.normSq (z i)) :=
    hnorm.comp (H i)
  have g : ContDiff ℝ k (fun z : CV 2 => conj (z 0) * z 1) :=
    (Complex.conjCLE.contDiff.comp (H 0)).mul (H 1)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((h 0).add (h 1)).div_const 2
  · exact ((h 0).sub (h 1)).div_const 2
  · exact Complex.reCLM.contDiff.comp g
  · exact Complex.imCLM.contDiff.comp g

end Spin

open scoped Matrix.Norms.Elementwise in
theorem S3.continuous_spin (n : ℕ) : Continuous (S3.spin n) :=
  (Spin.contDiff_sym_qmat (k := 0) n).continuous.comp continuous_subtype_val

theorem S3.continuous_spin_apply (n : ℕ) (i j : Spin.Ix n) :
    Continuous (fun q => S3.spin n q i j) :=
  (Spin.contDiff_sym_qmat_apply (k := 0) n i j).continuous.comp continuous_subtype_val

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
