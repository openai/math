module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Smooth
import OAI.NumberTheory.Langlands.LocalWD.Matrix

/-!
# Transferring identities back to positive periods

Two constructors (raw and split frame) to lighten later assembly.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF Filter Topology LocalWD
open scoped TensorProduct

variable {ι : Type}

section
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
  (f : A →ₐ[k] D)

theorem map_alg (X : Matrix ι ι k) :
    (X.map (algebraMap _ _)).map f = X.map (algebraMap _ _) :=
  Matrix.ext fun _ _ => f.commutes _

theorem map_scale (a : A) (X : Matrix ι ι A) :
    (a • X).map f = f a • (X.map f) :=
  Matrix.ext fun _ _ => map_mul f _ _

end

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]
variable (w : ℕ) (Y : Matrix ι ι (St p E))

theorem N_scale :
    (ts p E ^ w • Y).map (N p E) = ts p E ^ w • (Y.map (N p E)) :=
  Matrix.ext fun _ _ => N_ts _ _

theorem phi_scale :
    (ts p E ^ w • Y).map (φ p E 1) =
      (p : ℚ_[p]) ^ w • ts p E ^ w • (Y.map (φ p E 1)) := by
  rw [map_scale, map_pow, phi_ts, zpow_one, smul_pow, smul_assoc]

theorem N_mul (x y : St p E) :
    N p E (x * y) = N p E x * y + x * N p E y := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [add_mul, map_add, h, k, map_add, add_mul, add_mul, add_add_add_comm]
  | tmul =>
    induction y using TensorProduct.inductionOn with
    | add _ _ h k => rw [mul_add, map_add, h, k, map_add, mul_add, mul_add, add_add_add_comm]
    | tmul =>
      simp only [N, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
        BSt.N_mul, TensorProduct.tmul_add]

theorem N_matrix_mul [Fintype ι] (Z : Matrix ι ι (St p E)) :
    (Y * Z).map (N p E) = Y.map (N p E) * Z + Y * Z.map (N p E) := by
  ext
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    N_mul, Finset.sum_add_distrib]

variable {Y} in
theorem N_inv [Fintype ι] [DecidableEq ι] {Z R : Matrix ι ι (St p E)}
    (h : Y * Z = 1) (e : Y.map (N p E) = Y * R) :
    Z.map (N p E) = -(R * Z) := by
  have u := N_matrix_mul (1 : Matrix ι ι (St p E)) 1
  rw [one_mul, mul_one, one_mul] at u
  have v := N_matrix_mul Z Y
  rw [e, ← Matrix.mul_assoc Z, mul_eq_one_comm.mp h, one_mul] at v
  have s := congrArg (· * Z) v
  have e0 := add_right_cancel (u.symm.trans (zero_add _).symm)
  rw [e0, zero_mul, add_mul, mul_assoc, h, mul_one] at s
  exact eq_neg_of_add_eq_zero_left s.symm

variable {Y} in
omit [PeriodRingFacts] in
theorem phi_inv [Fintype ι] [DecidableEq ι] {Z F : Matrix ι ι (St p E)}
    (h : Y * Z = 1) (e : Y.map (φ p E 1) = Y * F) :
    F * Z.map (φ p E 1) = Z := by
  have u := congrArg (fun M => Z * (Matrix.map M (φ p E 1))) h
  rwa [Matrix.map_mul, e, mul_assoc Y, ← mul_assoc Z, mul_eq_one_comm.mp h, one_mul,
    map_one_mat, mul_one] at u

variable [Theory] [Theta] [PeriodRealization]
variable (X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p))

theorem mincl_diff :
    (X.map (diffL p E)).map (inclL p E) = -((X.map (inclL p E)).map (N p E)) :=
  Matrix.ext fun _ _ => inclL_diff _

theorem mincl_phi :
    (X.map (phiL p E)).map (inclL p E) = (X.map (inclL p E)).map (φ p E 1) :=
  Matrix.ext fun _ _ => inclL_phi _

theorem mincl_gal (g : Gp p) :
    (X.map (galoisL p E g)).map (inclL p E) = (X.map (inclL p E)).map (gal p E g) :=
  Matrix.ext fun _ _ => inclL_galois ..

theorem mincl_smul (a : ℚ_[p]) :
    (a • X).map (inclL p E) = a • (X.map (inclL p E)) :=
  Matrix.ext fun _ _ => (inclL p E).map_smul_of_tower a _

theorem mincl_neg :
    (-X).map (inclL p E) = -(X.map (inclL p E)) :=
  Matrix.ext fun _ _ => map_neg (inclL p E) _

theorem mplus :
    (X.map (toDRPlusL p E)).map (plus p E) = (X.map (inclL p E)).map (st p E) :=
  Matrix.ext fun _ _ => plus_toDR _

omit [PeriodRingFacts] [Theory] [Theta] [PeriodRealization] in
theorem mplus_const (M : Matrix ι ι (E ⊗[ℚ_[p]] QpBar p)) :
    (M.map (constDRPlusL p E)).map (plus p E) = M.map (bar p E) :=
  Matrix.ext fun _ _ => plus_const _

variable [TLaws] [Fintype ι] [DecidableEq ι]
variable {w Y} {Z : Matrix ι ι (St p E)}
variable {U V : Matrix ι ι (E ⊗[ℚ_[p]] Poly p)}
variable {F R : Matrix ι ι E}

omit [Fintype ι] [DecidableEq ι] in
theorem mincl_ext (e : U.map (inclL p E) = V.map (inclL p E)) : U = V :=
  Matrix.map_injective (inclL_injective p E) e

theorem left_right (hyz : Y * Z = 1)
    (hu : U.map (inclL p E) = Y) (hv : V.map (inclL p E) = ts p E ^ w • Z) :
    U * V = tL p E ^ w • (1 : Matrix ι ι _) ∧ V * U = tL p E ^ w • (1 : Matrix ι ι _) := by
  constructor <;> apply mincl_ext <;>
    rw [Matrix.map_mul, hu, hv, map_scale, map_pow, inclL_t, map_one_mat]
  · rw [Matrix.mul_smul, hyz]
  · rw [Matrix.smul_mul, mul_eq_one_comm.mp hyz]

theorem raw_of_lifts {H : Type} {i : H → Gp p} {ρ : H → Matrix ι ι E}
    (hyz : Y * Z = 1)
    (phiY : Y.map (φ p E 1) * F.map (algebraMap _ _) = Y)
    (nY : Y.map (N p E) = Y * R.map (algebraMap _ _))
    (galY : ∀ g, (ρ g).map (algebraMap _ _) * Y.map (gal p E (i g)) = Y)
    (hu : U.map (inclL p E) = ts p E ^ w • Y)
    (hv : V.map (inclL p E) = Z) :
    Nonempty (RawFrame w F R i ρ) := by
  have phiZ : Z.map (φ p E 1) = F.map (algebraMap _ _) * Z := by
    rw [← mul_one (Z.map _), ← hyz, ← mul_assoc, ← phiY, ← mul_assoc,
      ← Matrix.map_mul, mul_eq_one_comm.mp hyz, map_one_mat, one_mul]
  obtain ⟨h₁, h₂⟩ := left_right (mul_eq_one_comm.mp hyz) hv hu
  refine ⟨⟨V, U, h₁, h₂, ?_, ?_, ?_, ?_, fun g => ?_⟩⟩ <;>
    apply mincl_ext
  · rw [mincl_phi, Matrix.map_mul, map_alg, hv, phiZ]
  · rw [Matrix.map_mul, mincl_phi, map_alg, mincl_smul, hu, phi_scale,
      Matrix.smul_mul, Matrix.smul_mul, phiY]
  · rw [mincl_diff, Matrix.map_mul, map_alg, hv, N_inv hyz nY, neg_neg]
  · rw [mincl_diff, mincl_neg, Matrix.map_mul, map_alg, hu, N_scale, nY, Matrix.smul_mul]
  · rw [mincl_gal, Matrix.map_mul, map_alg, hv]
    exact inverse_gal hyz (galY g)

variable {P Q : Matrix ι ι (E ⊗[ℚ_[p]] QpBar p)}

omit [TLaws] [DecidableEq ι] in
theorem col_dvd_bias {a b : ι} {n : ℕ}
    (hu : U.map (inclL p E) = ts p E ^ w • Y)
    (hf : (Y.map (st p E) * P.map (bar p E)) a b ∈ fil p E (n-w : ℤ)) :
    tDRPlusL p E ^ n ∣ (U.map (toDRPlusL p E) * P.map (constDRPlusL p E)) a b := by
  apply dvd_of_fil
  rw [← Matrix.map_apply (f := plus p E), Matrix.map_mul, mplus, mplus_const, hu, map_scale,
    map_pow, st_ts, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simpa only [add_sub_cancel] using fil_mul (fil_pow w) hf

omit [TLaws] [DecidableEq ι] in
theorem row_dvd_bias {a b : ι} {n : ℕ}
    (hv : V.map (inclL p E) = ts p E ^ w • Z)
    (hf : (Q.map (bar p E) * Z.map (st p E)) a b ∈ fil p E (n-w : ℤ)) :
    tDRPlusL p E ^ n ∣ (Q.map (constDRPlusL p E) * V.map (toDRPlusL p E)) a b := by
  apply dvd_of_fil
  rw [← Matrix.map_apply (f := plus p E), Matrix.map_mul, mplus, mplus_const, hv, map_scale,
    map_pow, st_ts, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  simpa only [add_sub_cancel] using fil_mul (fil_pow w) hf

theorem split_of_lifts {ρ : Gp p → Matrix ι ι E} {h : ι → Fin (w+1)}
    (hyz : Y * Z = 1) (hF : IsUnit F) (hR : IsNilpotent R)
    (hrel : R * F = (p : ℚ_[p]) • (F * R))
    (phiY : Y.map (φ p E 1) = Y * F.map (algebraMap _ _))
    (nY : Y.map (N p E) = Y * R.map (algebraMap _ _))
    (galY : Smooth (𝓝 1) id ρ Y)
    (hu : U.map (inclL p E) = Y)
    (hv : V.map (inclL p E) = ts p E ^ w • Z)
    (hpq : P * Q = 1)
    (hc : ∀ a b, (Y.map (st p E) * P.map (bar p E)) a b ∈ fil p E (h b).val)
    (hr : ∀ a b, (Q.map (bar p E) * Z.map (st p E)) a b ∈ fil p E (-(h a).val : ℤ)) :
    Nonempty (SplitFrame w h ρ) := by
  obtain ⟨h₁, h₂⟩ := left_right hyz hu hv
  refine ⟨⟨⟨U, V, F, R, hF, hR, hrel, h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩, P, Q, hpq, ?_, ?_⟩⟩
  · apply mincl_ext
    rw [mincl_phi, Matrix.map_mul, map_alg, hu, phiY]
  · apply mincl_ext
    rw [Matrix.map_mul, map_alg, mincl_phi, mincl_smul, hv, phi_scale,
      Matrix.mul_smul, Matrix.mul_smul, phi_inv hyz phiY]
  · apply mincl_ext
    rw [mincl_diff, mincl_neg, Matrix.map_mul, map_alg, hu, nY]
  · apply mincl_ext
    rw [mincl_diff, Matrix.map_mul, map_alg, hv, N_scale, N_inv hyz nY, smul_neg,
      neg_neg, Matrix.mul_smul]
  · refine galY.mono fun g hg => mincl_ext ?_
    rw [Matrix.map_mul, map_alg, mincl_gal, hu]
    exact hg
  · exact fun a b => col_dvd_bias (Y := Y) (w := 0)
      (by rw [pow_zero, one_smul, hu]) (by simpa using hc a b)
  · exact fun a b => row_dvd_bias hv (by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (h a).isLt), sub_right_comm, sub_self, zero_sub]
      exact hr a b)

end OAI.ArithmeticGeometry.Langlands.PlusSt
