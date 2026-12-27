module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4
open scoped Real

def patchL (E : EC ℚ) (S : Finset Primes) (s : ℂ) : ℂ :=
  E.entireL s * ∏ q ∈ S, E.euler.D (ratPlace q) (s-1)

structure Signed (E : EC ℚ) (y : E.cofShape → ℤ) (n : ℕ)
    (S : Finset Primes) (x : Symbol (E.cof.shift n)) : Prop where
  backed : x.Backed
  arch : E.brace (fun i => (y i : ℂ)) x.arch =
    Complex.I * deriv (E.patchL S) (1-n) / (2*π)
  calibrated : E.Calibrated y n S x.arch

variable (E : EC ℚ) (S : Finset Primes)

lemma dues_ne {j : ℤ} (hj : j ≠ -1) : E.dues S j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => E.eulerCompatible.pFactor_ne_zero q hj

lemma dues_cast (j : ℤ) : (E.dues S j : ℂ) = ∏ q ∈ S, E.euler.D (ratPlace q) j := by
  simp [dues, E.eulerCompatible.cast_pFactor]

private lemma diff_prod :
    Differentiable ℂ (fun s => ∏ q ∈ S, E.euler.D (ratPlace q) (s-1)) := by
  have hd (q : Primes) : Differentiable ℂ (E.euler.D (ratPlace q)) :=
    fun z => (E.euler.analyticAt_D _ z).differentiableAt
  fun_prop

lemma differentiable_patchL : Differentiable ℂ (E.patchL S) :=
  E.entireL_differentiable.mul (diff_prod E S)

lemma deriv_patchL {n : ℕ} (hn : 0 < n) :
    deriv (E.patchL S) (1-n) = deriv E.entireL (1-n) * E.dues S (-(n : ℤ)) := by
  have hz : E.entireL (1-n) = 0 := by
    rw [show (1 : ℂ) - n = - ((n - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact E.entireL_neg_nat _
  unfold patchL
  rw [deriv_fun_mul (E.entireL_differentiable _) (diff_prod E S _), hz, zero_mul,
    add_zero, dues_cast, Int.cast_neg, Int.cast_natCast, sub_sub_cancel_left]

variable {E S} {y : E.cofShape → ℤ} {n : ℕ} {x : Symbol (E.cof.shift n)}

lemma calibrated_dues {a : E.cofShape → ℂ} :
    E.Calibrated y n S a ↔
      ‖E.brace (fun i => (y i : ℂ)) a‖ * (2 * Real.pi) ^ (2 * n + 1) =
        ‖E.euler.L n‖ * |(E.dues S (-(n:ℤ)) : ℝ)| *
          (E.conductor : ℝ) ^ n * (n - 1).factorial * n.factorial := by
  simp [Calibrated, dues, Finset.abs_prod]

lemma Signed.scale (hx : E.Signed y n S x) (hn : 0 < n) {T : Finset Primes}
    {r : ℚ} (he : E.dues T (-(n:ℤ)) = r * E.dues S (-(n:ℤ))) :
    E.Signed y n T (r • x) := by
  refine ⟨hx.backed.smul _, ?_, ?_⟩
  · rw [Symbol.arch_smul, ← Rat.cast_smul_eq_qsmul ℂ, brace_smul_right, hx.arch,
      E.deriv_patchL S hn, E.deriv_patchL T hn, he, Rat.cast_mul]
    ring
  · rw [calibrated_dues, Symbol.arch_smul, ← Rat.cast_smul_eq_qsmul ℂ, brace_smul_right,
      norm_mul, mul_assoc, calibrated_dues.mp hx.calibrated, Complex.norm_ratCast,
      he, Rat.cast_mul, abs_mul]
    ring

lemma euler_ne (E : EC ℚ) (hn : 0 < n) : E.euler.L n ≠ 0 :=
  E.eulerCompatible.good.L_ne_zero (by
    simp; linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn])

lemma Signed.ne (hx : E.Signed y n S x) (hn : 0 < n)
    (hd : E.dues S (-(n:ℤ)) ≠ 0) :
    E.brace (fun i => (y i : ℂ)) x.arch ≠ 0 := by
  have h := calibrated_dues.mp hx.calibrated
  intro e
  simpa [e, E.euler_ne hn, hd, E.conductor_pos.ne', Nat.factorial_ne_zero] using h.symm

open scoped _root_.Matrix

lemma shift_fixed (hy : E.Vane ((-1)^n) y) (R : Type) [CommRing R]
    (z : E.cofShape → R) :
    (E.cof.shift n).conj.castInt R *ᵥ z = z ↔
      E.cof.conj.castInt R *ᵥ z = (((-1 : ℤ)^n : ℤ) : R) • z := by
  have e : (E.cof.shift n).conj.castInt R =
      (((-1 : ℤ)^n : ℤ) : R) • E.cof.conj.castInt R := by
    ext; rw [Coeff.shift_conj, Matrix.castInt_apply, Matrix.smul_apply]; simp
  erw [e, Matrix.smul_mulVec]
  constructor
  · intro h
    conv_rhs => rw [← h, smul_smul, hy.sq, one_smul]
  · intro h
    rw [h, smul_smul, hy.sq, one_smul]

lemma Vane.complete {e : ℤ} (hy : E.Vane e y) :
    ∃ z, E.brace y z = -1 := by
  obtain ⟨z,hz⟩ := hy.pair
  exact ⟨(-1:ℤ) • z, by rw [brace_smul_right, hz, mul_one]⟩

lemma Vane.fixed_shift (hy : E.Vane ((-1)^n) y) {R : Type} [Field R] [CharZero R]
    (a : E.cofShape → R) :
    (E.cof.shift n).conj.castInt R *ᵥ a = a ↔
      E.brace (fun i => (y i : R)) a = 0 := by
  rw [shift_fixed hy, hy.ker]
  constructor
  · exact hy.spans (IsRegular.of_ne_zero (by norm_num))
  · rintro ⟨r,rfl⟩
    erw [Matrix.mulVec_smul, hy.cast R, smul_comm]

lemma Signed.deligne (hx : E.Signed y n S x) (hy : E.Vane ((-1)^n) y)
    (z : E.cofShape → ℤ) (hz : E.brace y z = -1) :
    (2:ℂ)⁻¹ • (star x.arch - x.arch) =
      (deriv (E.patchL S) (1-n) / (-2*π*Complex.I)) •
        (2:ℂ)⁻¹ • ((fun i => (z i : ℂ)) -
          (E.cof.shift n).conj.castInt ℂ *ᵥ (fun i => (z i : ℂ))) := by
  let c := deriv (E.patchL S) (1-n) / (-2*π*Complex.I)
  have cb : E.brace (fun i => (y i : ℂ)) (x.arch + c • (fun i => (z i : ℂ))) = 0 := by
    rw [brace_add_right, brace_smul_right, hx.arch, ← brace_cast, hz]
    unfold c
    push_cast
    field_simp
    simp
  have h := (hy.fixed_shift _).mpr cb
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.backed.arch_real] at h
  rw [smul_comm c, smul_sub c]
  exact congrArg ((2:ℂ)⁻¹ • ·) (sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm ..)))

lemma Signed.nonreal_of_ne (hx : E.Signed y n S x) (hy : E.Vane ((-1)^n) y)
    (hn : 0 < n) (hd : E.dues S (-(n:ℤ)) ≠ 0) :
    star x.arch ≠ x.arch := by
  rw [← hx.backed.arch_real]
  exact mt (hy.fixed_shift _).mp (hx.ne hn hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
