module

public import OAI.ArithmeticGeometry.Langlands.Word.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# Low and high digits over number fields

Small representatives in a number field of residues at one (coefficient)
place. Used e.g. in Paper 7 (lem:digits, def:high). The packing estimates
and existence are separated.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField Module

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Codec

omit [NumberField E] in
lemma mem (ι : E →+* K) (x : 𝓞 E) : ι x ∈ integers K := by
  have h : IsIntegral (integers K) (ι x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) ι (Subsingleton.elim _ _) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.property

/-- Induced homomorphism on integers. -/
def intHom (ι : E →+* K) : 𝓞 E →+* integers K :=
  (ι.comp (algebraMap (𝓞 E) E)).codRestrict _ (mem ι)

end Codec

variable (E K)

/-- Data of a small-representative system. -/
structure Codec where
  emb : E →+* K
  τ : ∀ {n}, Word K n → 𝓞 E
  τ_zero {n} : τ (0 : Word K n) = 0
  mk_τ {n} (x : Word K n) : Word.mk n (Codec.intHom emb (τ x)) = x
  base : ℝ
  one_lt_base : 1 < base
  base_pow_degree : base ^ finrank ℚ E = ((resChar K).val : ℝ) ^ absDegree K
  C : ℝ
  C_pos : 0 < C
  norm_τ_le {n} (x : Word K n) (σ : E →+* ℂ) : ‖σ (τ x)‖ ≤ C * base ^ n

variable {E K}

namespace Codec

attribute [simp] τ_zero

variable (c : Codec E K)

/-- Homomorphism on integers. -/
abbrev int := intHom c.emb

@[simp]
lemma coe_int (x : 𝓞 E) : (c.int x : K) = c.emb x := rfl

/-- Reduction. -/
def red (n : ℕ) : 𝓞 E →+* Word K n :=
  (Word.mk n).comp c.int

variable {b m n : ℕ}

lemma red_apply (n : ℕ) (x : 𝓞 E) : c.red n x = Word.mk n (c.int x) := rfl

@[simp]
lemma red_τ (x : Word K n) : c.red n (c.τ x) = x := c.mk_τ x

@[simp]
lemma reduce_red (h : m ≤ n) (x : 𝓞 E) :
    Word.reduce h (c.red n x) = c.red m x :=
  Word.reduce_mk h _

lemma red_surjective (n : ℕ) : Function.Surjective (c.red n) :=
  fun x => ⟨_, c.red_τ x⟩

lemma base_pos : 0 < c.base := lt_trans zero_lt_one c.one_lt_base

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  (d : Codec E L)

/-- Recode at the other place. -/
def move (m : ℕ) (x : Word K n) : Word L m :=
  d.red m (c.τ x)

/-- Recode at the same place; a section of reduction when increasing precision. -/
def shift (m : ℕ) (x : Word K n) : Word K m :=
  c.red m (c.τ x)

/-- Low digits through height `b`, viewed in full height `n`. -/
def low (h : b ≤ n) (x : Word K n) : Word K n :=
  c.shift n (Word.reduce h x)

/-- High digits above `b`, viewed in full height `n`. -/
def high (h : b ≤ n) (x : Word K n) : Word K n :=
  x - c.low h x

@[simp]
lemma move_zero : c.move d m (0 : Word K n) = 0 := by simp [move]

@[simp]
lemma shift_zero : c.shift m (0 : Word K n) = 0 := c.move_zero c

@[simp]
lemma low_zero (h : b ≤ n) : c.low h 0 = 0 := by simp [low]

@[simp]
lemma high_zero (h : b ≤ n) : c.high h 0 = 0 := by simp [high]

@[simp]
lemma reduce_shift (h : m ≤ n) (x : Word K m) :
    Word.reduce h (c.shift n x) = x := by simp [shift]

@[simp]
lemma shift_self (x : Word K n) : c.shift n x = x := c.red_τ x

@[simp]
lemma reduce_low (h : b ≤ n) (x : Word K n) :
    Word.reduce h (c.low h x) = Word.reduce h x := c.reduce_shift h _

@[simp]
lemma reduce_high (h : b ≤ n) (x : Word K n) :
    Word.reduce h (c.high h x) = 0 := by simp [high]

lemma low_add_kernel (h : b ≤ n) (x : Word K n) {y : Word K n}
    (hy : Word.reduce h y = 0) :
    c.low h (x + y) = c.low h x := by simp [low, hy]

lemma high_add_kernel (h : b ≤ n) (x : Word K n) {y : Word K n}
    (hy : Word.reduce h y = 0) :
    c.high h (x + y) = c.high h x + y := by
  rw [high, low_add_kernel _ _ _ hy, high, add_sub_right_comm]

lemma high_kernel (h : b ≤ n) {y : Word K n}
    (hy : Word.reduce h y = 0) : c.high h y = y := by
  simp [high, low, hy]

@[simp]
lemma low_low (h : b ≤ n) (x : Word K n) :
    c.low h (c.low h x) = c.low h x := by
  rw [low, reduce_low]; rfl

@[simp]
lemma high_high (h : b ≤ n) (x : Word K n) :
    c.high h (c.high h x) = c.high h x :=
  c.high_kernel h (c.reduce_high ..)

@[simp]
lemma low_high (h : b ≤ n) (x : Word K n) : c.low h (c.high h x) = 0 := by
  simp [low]

@[simp]
lemma high_low (h : b ≤ n) (x : Word K n) : c.high h (c.low h x) = 0 := by
  simp [high]

@[simp]
lemma low_bot (x : Word K n) : c.low (Nat.zero_le n) x = 0 := by
  have e : (1 : Word K 0) = 0 := by
    simpa using Word.pow_eq_zero (K := K) (n := 0)
  have e' : Word.reduce (Nat.zero_le n) x = 0 := by
    rw [← one_mul (Word.reduce _ x), e, zero_mul]
  simp [low, e']

@[simp]
lemma high_bot (x : Word K n) : c.high (Nat.zero_le n) x = x := by simp [high]

end Codec
end OAI.ArithmeticGeometry.Langlands
