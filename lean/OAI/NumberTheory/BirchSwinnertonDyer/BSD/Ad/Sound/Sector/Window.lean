module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Query
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Scalar windowed subsampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

namespace Sector
open Note Polynomial
open scoped Real

variable {n L M K D : ℕ}

def phase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

def rotation (n j : ℕ) : ℂ := phase (2 * π * j / n)


@[simp] lemma norm_phase (θ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma phase_ne (θ) : phase θ ≠ 0 := Complex.exp_ne_zero _
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (a b) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] lemma norm_rotation (n j) : ‖rotation n j‖ = 1 := norm_phase _
@[simp] lemma rotation_ne (n j) : rotation n j ≠ 0 := phase_ne _
@[simp] lemma rotation_zero (n) : rotation n 0 = 1 := by simp [rotation]

lemma rotation_sum (hn : 0 < n) (a : ℤ) :
    (∑ j : Fin n, rotation n j ^ a) = if (n:ℤ) ∣ a then (n:ℂ) else 0 := by
  let z := Complex.exp (2 * π * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp _ hn.ne'
  have e (j : ℕ) : rotation n j = z ^ j := by
    rw [rotation, phase, show z = _ from rfl, ← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  have comm (j : ℕ) : (z^j)^a = (z^a)^j := by
    rw [← zpow_natCast z, ← zpow_natCast (z^a), ← zpow_mul, ← zpow_mul, mul_comm]
  simp_rw [e, comm]
  rw [Fin.sum_univ_eq_sum_range (fun j => (z^a)^j)]
  classical
  simp only [← hz.zpow_eq_one_iff_dvd]
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, ← comm, hz.pow_eq_one]
    simp


variable {p : ℂ[X]}

lemma aliasing (hn : 0 < n) (hp : p.natDegree < D) (z : ℂ) (a : ℤ) :
    (∑ j : Fin n, p.eval (z * rotation n j) * rotation n j ^ a) =
      ∑ i ∈ Finset.range D, p.coeff i * z^i *
        (if (n:ℤ) ∣ i + a then (n:ℂ) else 0) := by
  simp_rw [eval_eq_sum_range' hp, Finset.sum_mul, mul_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← rotation_sum hn, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [zpow_add₀ (rotation_ne _ _), zpow_natCast]
  ring

lemma coeff_dft (hp : p.natDegree < D) (z : ℂ) {k : ℕ} (hk : k < D) :
    (∑ j : Fin D, p.eval (z * rotation D j) * rotation D j ^ (-(k:ℤ))) =
      p.coeff k * z^k * D := by
  rw [aliasing (by omega) hp, Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [_root_.ite_eq_right, mul_zero]
    intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  · simp [hk]


lemma coeff_bound (hp : p.natDegree < D) (z : ℂ) (k : ℕ) {B : ℝ}
    (h : ∀ j : Fin D, ‖p.eval (z * rotation D j)‖ ≤ B) :
    ‖p.coeff k‖ * ‖z‖^k ≤ B := by
  have dp : 0 < D := by omega
  by_cases hk : k < D
  · rw [← mul_le_mul_iff_left₀ (show 0 < (D:ℝ) by positivity), ← norm_pow, ← norm_mul,
      ← Complex.norm_natCast, ← norm_mul, ← coeff_dft hp z hk]
    refine (norm_sum_le ..).trans ?_
    simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ B
      (fun (j : Fin D) _ => h j)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    exact (norm_nonneg _).trans (h ⟨0,dp⟩)

lemma coeff_unit (hp : p.natDegree < D) (k : ℕ) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) :
    ‖p.coeff k‖ ≤ B := by
  simpa using coeff_bound hp 1 k (fun j => h _ (by simp))


lemma alias_bound (hn : 0 < n) (hp : p.natDegree < D) {z : ℂ} (hz : ‖z‖ = 1) {B : ℝ}
    (h : ∀ j : Fin D, ‖p.coeff (n * j)‖ ≤ B) :
    ‖∑ j : Fin n, p.eval (z * rotation n j)‖ ≤ D * (n * B) := by
  have e := aliasing hn hp z 0
  simp only [zpow_zero,mul_one,add_zero] at e
  rw [e]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_range D]
  conv_lhs => rw [Finset.card_range]
  refine Finset.sum_le_card_nsmul _ _ _ (fun i hi => ?_)
  split_ifs with hv
  · rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_natCast, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨j, rfl⟩ : n ∣ i := by exact_mod_cast hv
    exact h ⟨j, (Nat.le_mul_of_pos_left j hn).trans_lt (Finset.mem_range.mp hi)⟩
  · rw [mul_zero, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (h ⟨i,Finset.mem_range.mp hi⟩))


def index : Band L M → ℕ
  | .inl i => L - (i + 1)
  | .inr j => L + j

lemma index_eq (i : Band L M) : (index i : ℤ) = tone i + L := by
  cases i <;> simp [index,tone,minus] <;> omega

lemma index_lt (i : Band L M) : index i < L + M := by
  cases i <;> simp [index]
  omega

lemma index_injective : Function.Injective (index (L:=L) (M:=M)) := by
  rintro (i|i) (j|j) h <;> simp [index] at * <;> omega

variable (v : Band L M → ℂ)

/-- Shifted Laurent polynomial. -/
def poly : (Band L M → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun v := ∑ i, monomial (index i) (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]


lemma poly_eval (z : ℂ) :
    (poly v).eval z = ∑ i, v i * z ^ index i := by
  simp [poly,eval_finsetSum]

lemma poly_eval_shift {z : ℂ} (hz : z ≠ 0) :
    (poly v).eval z = z^L * (∑ i, z ^ tone i * v i) := by
  rw [poly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← zpow_natCast, index_eq, zpow_add₀ hz, zpow_natCast]
  ring

lemma poly_coeff (i : Band L M) :
    (poly v).coeff (index i) = v i := by
  cases i <;> simp [poly,finsetSum_coeff,coeff_monomial,index_injective.eq_iff]

lemma poly_degree (hl : 0 < L) :
    (poly v).natDegree < L+M := by
  by_cases h : poly v = 0
  · rw [h,natDegree_zero]; omega
  rw [natDegree_lt_iff_degree_lt h, degree_lt_iff_coeff_zero]
  intro n hn
  have neq (i : Band L M) := ((index_lt i).trans_le hn).ne
  simp [poly, finsetSum_coeff, coeff_monomial, neq]

lemma poly_lower (hl : 0 < L) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖(poly v).eval z‖ ≤ B) :
    ‖v‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h 1 (by simp)))).mpr (fun i => ?_)
  rw [← poly_coeff v i]
  exact coeff_unit (poly_degree v hl) _ h


lemma poly_key (i : Band L M) (z : ℂ) :
    (poly (key i)).eval z = z ^ index i := by
  rw [poly_eval]
  classical
  cases i <;> simp [key,Pi.single_apply]

def base (θ : ℝ) (z : ℂ) := (1 + z / phase θ) / 2

def basePoly (θ : ℝ) : ℂ[X] :=
  C (1/2) * (1 + C ((phase θ)⁻¹) * X)

lemma basePoly_eval (θ z) : (basePoly θ).eval z = base θ z := by
  simp [basePoly,base]
  ring

lemma basePoly_degree (θ) : (basePoly θ).natDegree ≤ 1 :=
  (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le (by simp)
    ((natDegree_C_mul_le ..).trans (by simp))))

lemma base_radius (θ : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖base θ z‖ ≤ ‖z‖ := by
  rw [base, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le ..).trans ?_
  rw [norm_div, norm_phase, div_one, norm_one]
  linarith

def window (K : ℕ) (θ : ℝ) (v : Band L M → ℂ) : ℂ[X] :=
  poly v * basePoly θ ^ K

variable (K) (θ : ℝ)

lemma window_eval (z : ℂ) :
    (window K θ v).eval z = (poly v).eval z * base θ z ^ K := by
  simp [window,basePoly_eval]


lemma window_degree (hl : 0 < L) :
    (window K θ v).natDegree < L+M+K := by
  refine natDegree_mul_le.trans_lt (add_lt_add_of_lt_of_le (poly_degree v hl)
    (natDegree_pow_le.trans ?_))
  simpa using Nat.mul_le_mul_left K (basePoly_degree θ)

/-- Multiply by the sector window and sample every n'th coefficient. -/
def extract (K n : ℕ) (θ : ℝ) :
    (Band L M → ℂ) →ₗ[ℂ] Fin (L+M+K) → ℂ where
  toFun v j := (window K θ v).coeff (n * j)
  map_add' v w := by funext j; simp [window,add_mul]
  map_smul' c v := by funext j; simp only [window,map_smul,smul_mul_assoc,coeff_smul,
    RingHom.id_apply,Pi.smul_apply]

lemma extract_key (hl : 0 < L) (i : Band L M) j :
    ‖extract K n θ (key i) j‖ ≤ 1 := by
  refine coeff_unit (window_degree _ _ _ hl) _ (fun z hz => ?_)
  rw [window_eval,poly_key,norm_mul,norm_pow,norm_pow,hz,one_pow,one_mul]
  exact pow_le_one₀ (norm_nonneg _) ((base_radius θ (le_of_eq hz.symm)).trans_eq hz)

lemma extract_sum (hl : 0 < L) (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) {B : ℝ}
    (h : ∀ j, ‖extract K n θ v j‖ ≤ B) :
    ‖∑ j : Fin n, (window K θ v).eval (z * rotation n j)‖ ≤
      ((L+M+K : ℕ) : ℝ) * (n * B) :=
  alias_bound hn (window_degree _ _ _ hl) hz h


lemma extract_outer (hl : 0 < L) {s : ℝ} {z : ℂ} (hz : ‖z‖ = Real.exp s) {B : ℝ}
    (h : ∀ j : Fin (L+M+K),
      let w := z * rotation (L+M+K) j
      ‖base θ w ^ K * ∑ i, w ^ tone i * v i‖ ≤ B) (j) :
    Real.exp (-(s*L) + (s*n) * (j.val : ℝ)) * ‖extract K n θ v j‖ ≤ B := by
  have zp : 0 < ‖z‖ := hz ▸ Real.exp_pos s
  rw [← mul_le_mul_iff_right₀ (pow_pos zp L), ← mul_assoc,
      show ‖z‖ ^ L * _ = ‖z‖ ^ (n * j.val) from ?_, mul_comm _ ‖_‖]
  · refine coeff_bound (window_degree K v θ hl) z _ (fun i => ?_)
    rw [window_eval, poly_eval_shift v (mul_ne_zero (norm_pos_iff.mp zp) (rotation_ne _ _)),
      mul_assoc, mul_comm _ (base _ _ ^ K), norm_mul, norm_pow, norm_mul,
      norm_rotation, mul_one]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  · rw [hz, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

end Sector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
