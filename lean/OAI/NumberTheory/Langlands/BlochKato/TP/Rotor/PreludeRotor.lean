module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Coefficient systems for the two carriers

They'll be coupled at good primes by **positive-wind** laws.
Here `X` is for the archimedean, `P` the p-adic carrier.
We use arithmetic Frobenius, so that e.g. the Tate cyclotomic
character of exponent n has exponent +n for elapsed positive time.

For our original motive the rate is 1/2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

structure Rotor (K : Type) (p : ℕ) [Fact p.Prime] (J : Type) where
  X : TimeGroup K → Matrix J J ℝ
  P : AbsGal ℚ → Matrix J J ℤ_[p]
  rate : ℝ

namespace Rotor

open ArithmeticGeometry.Langlands

open TimeGroup

variable {K : Type} {p : ℕ} [Fact p.Prime] {J : Type} (R : Rotor K p J)

def U (g : K) : Matrix J J ℝ := R.X (1, g)

/-- Twist by a nonnegative power of the cyclotomic character. -/
def twist (n : ℕ) : Rotor K p J where
  X z := scale z ^ n • R.X z
  P σ := (cyclo ℚ p σ : ℤ_[p]) ^ n • R.P σ
  rate := R.rate + n

@[simp] theorem twist_U (n : ℕ) (g : K) : (R.twist n).U g = R.U g := by
  change Real.exp 0 ^ n • R.U g = _
  rw [Real.exp_zero, one_pow, one_smul]

section
variable (K p J) [DecidableEq J]

def trivial : Rotor K p J where
  X _ := 1
  P _ := 1
  rate := 0

/-- Tate cyclotomic power with this multiplicity. -/
def tate (n : ℕ) : Rotor K p J :=
  (trivial K p J).twist n

@[simp] theorem tate_U (n) (g : K) : (tate K p J n).U g = 1 := by simp [tate]; rfl
@[simp] theorem tate_rate (n) : (tate K p J n).rate = n := zero_add _
end

section
variable [Group K] [TopologicalSpace K]

/-- The given Lie quotient sees the matrix coefficients. -/
def Lesser (q : LieQuotient K) : Prop :=
  ∀ g h : K, q.proj g = q.proj h → R.U g = R.U h

theorem Lesser.mono {R : Rotor K p J} {q} (h : R.Lesser q) {q'} (le : q ≤ q') :
    R.Lesser q' := by
  intro x y e
  apply h
  simpa using congrArg (LieQuotient.projOfLE le) e

theorem lesser_tate [DecidableEq J] (n : ℕ) (q : LieQuotient K) :
    (tate K p J n).Lesser q :=
  fun _ _ _ => by simp

@[simp] theorem lesser_twist_iff (n : ℕ) (q : LieQuotient K) :
    (R.twist n).Lesser q ↔ R.Lesser q := by simp only [Lesser, twist_U]

variable [Fintype J] [DecidableEq J]

structure Sound : Prop where
  X_continuous : Continuous R.X
  X_one : R.X 1 = 1
  X_mul (a b) : R.X (a*b) = R.X a * R.X b
  X_time (z : TimeGroup K) : R.X z = Real.exp (R.rate * z.1.toAdd) • R.U z.2
  P_continuous : Continuous R.P
  P_one : R.P 1 = 1
  P_mul (a b) : R.P (a*b) = R.P a * R.P b

variable {R}

theorem Sound.U_continuous (h : R.Sound) : Continuous R.U :=
  h.X_continuous.comp (continuous_const.prodMk continuous_id)

theorem Sound.U_one (h : R.Sound) : R.U 1 = 1 := h.X_one

theorem Sound.U_mul (h : R.Sound) (g k : K) : R.U (g*k) = R.U g * R.U k := by
  unfold U
  rw [← h.X_mul, Prod.mk_mul_mk, mul_one]

theorem Sound.twist (h : R.Sound) (n : ℕ) : (R.twist n).Sound where
  X_continuous := (continuous_scale.pow _).smul h.X_continuous
  X_one := by simp [Rotor.twist, h.X_one]
  X_mul a b := by
    simp only [Rotor.twist, scale_mul, mul_pow, h.X_mul]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  X_time z := by
    rw [twist_U]
    change Real.exp _ ^ n • R.X z = Real.exp ((R.rate + n) * _) • _
    rw [h.X_time, smul_smul, add_mul, Real.exp_add, Real.exp_nat_mul, mul_comm]
  P_continuous := ((Units.continuous_val.comp (cyclo ℚ p).continuous).pow _).smul h.P_continuous
  P_one := by simp [Rotor.twist, h.P_one]
  P_mul a b := by
    simp only [Rotor.twist, map_mul, Units.val_mul, mul_pow, h.P_mul]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem sound_trivial : (trivial K p J).Sound where
  X_continuous := continuous_const
  X_one := rfl
  X_mul _ _ := (mul_one (1 : Matrix J J ℝ)).symm
  X_time _ := by simp [U, trivial]
  P_continuous := continuous_const
  P_one := rfl
  P_mul _ _ := (mul_one (1 : Matrix J J ℤ_[p])).symm

theorem sound_tate (n : ℕ) : (tate K p J n).Sound :=
  sound_trivial.twist n

theorem Sound.X_bound [CompactSpace K] (h : R.Sound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : TimeGroup K) (i j : J),
      |R.X z i j| ≤ C * Real.exp (R.rate * z.1.toAdd) := by
  have hc : Continuous fun g => fun i j => R.U g i j := h.U_continuous
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  refine ⟨‖fun i j => R.U g i j‖ + 1, by positivity, fun z i j => ?_⟩
  rw [h.X_time, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact le_trans ((norm_le_pi_norm (fun k => R.U z.2 i k) j).trans
    (norm_le_pi_norm (fun i j => R.U z.2 i j) i))
    ((hg (Set.mem_univ z.2)).trans (le_add_of_nonneg_right zero_le_one))

end

/-! Catalyst arithmetic. Here J = D × I. Thus the two actions live on this
fixed multiplicity. The catalyst axis is D, the wind multiplicity I.
Block trace needs no ring structure on I. -/

section
variable {D I : Type} {A : Type*}

def sumDiag [Fintype D] [AddCommMonoid A] (M : Matrix (D × I) (D × I) A) :
    Matrix I I A :=
  Matrix.of fun i j => ∑ d, M (d,i) (d,j)

/-- Matrix for the generator: coevaluation and apply M. -/
def gCount (M : Matrix (D × I) (D × I) A) : Matrix ((D × I) × D) I A :=
  Matrix.of fun jd i => M jd.1 (jd.2, i)

/-- Matrix for the detector: apply M and evaluation. -/
def dCount (M : Matrix (D × I) (D × I) A) : Matrix I ((D × I) × D) A :=
  Matrix.of fun i jd => M (jd.2, i) jd.1

theorem dCount_mul_gCount [Fintype D] [Fintype I] [NonUnitalNonAssocSemiring A]
    (M N : Matrix (D × I) (D × I) A) :
    dCount M * gCount N = sumDiag (M * N) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

end

variable {D I : Type} [Fintype I] [DecidableEq D] [DecidableEq I]

/-- Finitely many archimedean samples suffice to generate and detect
on all the catalyst coordinates.
The samples aren't required distinct. -/
def Awake (R : Rotor K p (D × I)) : Prop :=
  (∃ (n : ℕ) (g : Fin n → K) (b : Fin n → Matrix I ((D × I) × D) ℝ),
    ∑ i, gCount (R.U (g i)) * b i = 1) ∧
  (∃ (n : ℕ) (g : Fin n → K) (b : Fin n → Matrix ((D × I) × D) I ℝ),
    ∑ i, b i * dCount (R.U (g i)) = 1)

@[simp] theorem awake_twist_iff (R : Rotor K p (D × I)) (n : ℕ) :
    (R.twist n).Awake ↔ R.Awake := by simp only [Awake, twist_U]

end Rotor
end OAI.NumberTheory.Langlands.BlochKato.TP
