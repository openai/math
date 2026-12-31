module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive
public import OAI.LinearAlgebra.Langlands.BinaryJet.Bound

/-!
# Binary bases at sites

Use a small integral unimodular matrix with prescribed first row
(denominator, numerator) stripped of the dyadic phase. Then multiply
second column by the phase. This basis is Galois compatible and gives
height bounds also for the inverse.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet

private lemma complete_pos {a b : ℕ} (h : a.Coprime b)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ x : ℤ × ℤ, a * x.2 - b * x.1 = 1 ∧ |x.1| ≤ (a : ℤ) ∧ |x.2| ≤ (b : ℤ) := by
  obtain ⟨u, v, huv⟩ := h.isCoprime
  let q := (-u) / (b : ℤ)
  let y := u + b * (q+1)
  let x := -v + a * (q+1)
  have e : a * y - b * x = 1 := by dsimp [x, y]; linear_combination huv
  have a₁ : (0 : ℤ) < a := by positivity
  have b₁ : (0 : ℤ) < b := by positivity
  have hy : 0 < y ∧ y ≤ b := by
    unfold y q
    rw [mul_add, mul_one]
    have := Int.emod_add_mul_ediv (-u) b
    have := Int.emod_nonneg (-u) b₁.ne'
    have := Int.emod_lt_of_pos (-u) b₁
    omega
  have hx : 0 ≤ x ∧ x ≤ a := by
    constructor <;> apply le_of_mul_le_mul_left _ b₁
    · linarith [mul_pos a₁ hy.1]
    · linarith [mul_le_mul_of_nonneg_left hy.2 a₁.le]
  exact ⟨(x, y), e, (abs_of_nonneg hx.1).le.trans hx.2, (abs_of_pos hy.1).le.trans hy.2⟩

open Classical in
def transverse (a b : ℕ) : ℤ × ℤ :=
  if a = 0 then (-1, 0) else if b = 0 then (0, 1) else
    if h : ∃ x : ℤ × ℤ, a*x.2 - b*x.1 = 1 ∧ |x.1| ≤ (a : ℤ) ∧ |x.2| ≤ (b : ℤ)
    then h.choose else 0

lemma transverse_spec {a b : ℕ} (h : a.Coprime b) :
    a * (transverse a b).2 - b * (transverse a b).1 = 1 ∧
    |(transverse a b).1| ≤ max (a : ℤ) b ∧ |(transverse a b).2| ≤ max (a : ℤ) b := by
  unfold transverse
  split_ifs with ha hb ex
  · subst a
    have : b = 1 := by simpa using h
    subst b; decide
  · subst b
    have : a = 1 := by simpa using h
    subst a; decide
  · obtain ⟨d, x, y⟩ := ex.choose_spec
    exact ⟨d, le_max_of_le_left x, le_max_of_le_right y⟩
  · exact (ex (complete_pos h (by omega) (by omega))).elim

variable (P : Site)

def aux := transverse P.nDen P.nNum

def plain : M ℤ := !![P.nDen, P.nNum; P.aux.1, P.aux.2]
def unplain : M ℤ := !![P.aux.2, -(P.nNum:ℤ); -P.aux.1, P.nDen]

lemma plain_mul_unplain : P.plain * P.unplain = 1 := by
  have h : P.nDen * P.aux.2 - P.nNum * P.aux.1 = 1 :=
    (transverse_spec P.coprime.symm).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plain, unplain, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma norm_aux :
    ‖(P.aux.1 : ℂ)‖ ≤ Real.exp P.height ∧ ‖(P.aux.2 : ℂ)‖ ≤ Real.exp P.height := by
  obtain ⟨_, x, y⟩ := transverse_spec P.coprime.symm
  rw [exp_height, max_comm]
  simp only [aux, Complex.norm_intCast]
  constructor
  · exact_mod_cast x
  · exact_mod_cast y

lemma norm_plain (i j) : ‖(P.plain i j : ℂ)‖ ≤ Real.exp P.height := by
  obtain ⟨x, y⟩ := norm_aux P
  rw [exp_height] at *
  fin_cases i <;> fin_cases j <;> first | exact x | exact y | simp [plain]

lemma norm_unplain (i j) : ‖(P.unplain i j : ℂ)‖ ≤ Real.exp P.height := by
  obtain ⟨x, y⟩ := norm_aux P
  rw [exp_height] at *
  fin_cases i <;> fin_cases j
  · exact y
  · simp [unplain]
  · simpa [unplain] using x
  · simp [unplain]

section
variable {R : Type*} [CommRing R]

def twist (z : R) : M R := Matrix.diagonal (fun i => if i = 0 then 1 else z)

lemma twist_mul {z w : R} (h : z * w = 1) : twist z * twist w = 1 := by
  rw [twist, twist, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  by_cases hi : i = 0 <;> simp [hi, h]

lemma sym_twist (d : ℕ) (z : R) :
    sym d (twist z) = Matrix.diagonal (fun i => z ^ i.val) := by
  ext i j
  simp only [sym, Matrix.of_apply, col, lin, twist]
  simp [-map_pow, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_X_pow, Matrix.diagonal_apply,
    ← Fin.ext_iff]
  split <;> simp_all
end

variable {F : LField}

def zeta (F : LField) (P : Site) : 𝓞 F := DyadRoot.eval' F P.phase

open Classical in
def zinv (F : LField) (P : Site) : 𝓞 F :=
  if h : IsUnit (P.zeta F) then ↑(h.unit⁻¹) else 0

lemma Over.zmul {P : Site} (h : P.Over F) : P.zeta F * P.zinv F = 1 := by
  have u : IsUnit (P.zeta F) := h.phase.isUnit
  simp [zinv, u]

def basis (F : LField) (P : Site) : M (𝓞 F) :=
  P.plain.map (Int.castRingHom _) * twist (P.zeta F)
def dual (F : LField) (P : Site) : M (𝓞 F) :=
  twist (P.zinv F) * P.unplain.map (Int.castRingHom _)

lemma Over.inv {P : Site} (h : P.Over F) : P.basis F * P.dual F = 1 := by
  rw [basis, dual, ← mul_assoc, mul_assoc _ (twist (P.zeta F)), twist_mul h.zmul,
    mul_one, ← Matrix.map_mul, plain_mul_unplain, Matrix.map_one] <;> simp

lemma basis_den : P.basis F 0 0 = P.den' F := by simp [basis, twist, plain, den'_eq]
lemma basis_num : P.basis F 0 1 = P.num' F := by simp [basis, twist, plain, num'_eq, zeta]

lemma transition {Q : Site} (h : Q.Over F) :
    (P.basis F * Q.dual F) 0 1 = P.det' F Q * Q.zinv F := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, basis_den, basis_num]
  simp [dual, twist, unplain, det', den'_eq, num'_eq]
  have e := h.zmul
  unfold zeta at e
  linear_combination (P.nDen : 𝓞 F) * Q.nNum * e

lemma Over.norm_zeta {P : Site} (h : P.Over F) (f : 𝓞 F →+* ℂ) :
    ‖f (P.zeta F)‖ = 1 := by
  obtain ⟨m, hm⟩ := DyadRoot.exists_mem_grid P.phase
  have e : f (P.zeta F) ^ (2 ^ m : ℕ) = 1 := by
    rw [← map_pow, zeta, h.phase.pow_eq_one hm, map_one]
  apply (pow_left_strictMonoOn₀ (n := 2^m) (by positivity)).injOn (norm_nonneg _) zero_le_one
  dsimp only
  rw [one_pow, ← norm_pow, e, norm_one]

lemma Over.norm_zinv {P : Site} (h : P.Over F) (f : 𝓞 F →+* ℂ) :
    ‖f (P.zinv F)‖ = 1 := by
  rw [← one_mul ‖_‖, ← h.norm_zeta f, ← norm_mul, ← map_mul, h.zmul,
    map_one, norm_one, h.norm_zeta]

lemma Over.norm_basis {P : Site} (h : P.Over F) (f : 𝓞 F →+* ℂ) (i j) :
    ‖f (P.basis F i j)‖ ≤ Real.exp P.height := by
  rw [basis, twist, Matrix.mul_diagonal, Matrix.map_apply, map_mul, norm_mul]
  split <;> simpa [h.norm_zeta] using P.norm_plain i j

lemma Over.norm_dual {P : Site} (h : P.Over F) (f : 𝓞 F →+* ℂ) (i j) :
    ‖f (P.dual F i j)‖ ≤ Real.exp P.height := by
  rw [dual, twist, Matrix.diagonal_mul, Matrix.map_apply, map_mul, norm_mul]
  split <;> simpa [h.norm_zinv] using P.norm_unplain i j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
