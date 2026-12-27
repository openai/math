module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SouleDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
The levels, and a weight attached to each root.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Finset Split
open Nat (Primes)

variable {p : Primes} {d : Bool} {n : ℕ} {ζ : Ω}

/-! ## Levels -/

lemma modulus_pos (d : Bool) : 0 < modulus d := by cases d <;> decide

instance (d : Bool) : NeZero (modulus d) := ⟨(modulus_pos d).ne'⟩

lemma tower_next (p : Primes) (d : Bool) (n : ℕ) :
    tower p d (n+1) = tower p d n * p.val := by
  unfold tower
  rw [pow_succ, mul_right_comm]

lemma tower_one (p : Primes) (d : Bool) : tower p d 1 = N p d := by
  rw [tower, pow_one]; rfl

lemma pos : 0 < tower p d n :=
  Nat.mul_pos (pow_pos p.prop.pos _) (modulus_pos _)

lemma p_tower (hn : 1 ≤ n) : p.val ∣ tower p d n :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

lemma high (hn : 1 ≤ n) : 1 < tower p d n :=
  p.prop.one_lt.trans_le (Nat.le_of_dvd pos (p_tower hn))

lemma down (hn : 1 ≤ n) :
    ζ ∈ level (tower p d (n+1)) ↔ ζ ^ p.val ∈ level (tower p d n) := by
  rw [down_level p pos, tower_next]
  simp [p_tower hn]

lemma sum_down_p {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n) (f : Ω → M) :
    ∑ ζ ∈ level (tower p d n), ∑ ξ ∈ kids p ζ, f ξ =
      ∑ ξ ∈ level (tower p d (n+1)), f ξ := by
  rw [sum_down p pos, _root_.ite_eq_left (p_tower hn), add_zero, tower_next]

lemma root_next (n : ℕ) (g : ΓQ) :
    g (bettiRoot (tower p d (n+1))) ^ p.val = g (bettiRoot (tower p d n)) := by
  rw [tower_next, ← map_pow, bettiRoot_mul_pow _ _ p.prop.ne_zero]

lemma agree_iff (N : ℕ) [NeZero N] (g h : ΓQ) :
    g (bettiRoot N) = h (bettiRoot N) ↔ cycMod ℚ N g = cycMod ℚ N h := by
  have z := bettiRoot_primitive (NeZero.ne N)
  rw [Units.ext_iff, cycMod_unique g z, ← (cycMod_unique h z _).mp rfl]

lemma agree_dvd {N M : ℕ} (d : N ∣ M) (hM : 0 < M)
    {g h : ΓQ} (eq : g (bettiRoot M) = h (bettiRoot M)) :
    g (bettiRoot N) = h (bettiRoot N) := by
  obtain ⟨k, rfl⟩ := d
  rw [← bettiRoot_mul_pow N k (by rintro rfl; simp at hM), map_pow, map_pow, eq]

lemma χ_eq {g h : ΓQ}
    (he : cycMod ℚ (modulus d) g = cycMod ℚ (modulus d) h) : χ d g = χ d h := by
  cases d
  · rfl
  · change cycMod ℚ 4 g = cycMod ℚ 4 h at he
    rw [χ_true, χ_true, val_gaussChar, val_gaussChar, he]

lemma χ_cases (d : Bool) (g : ΓQ) : χ d g = 1 ∨ χ d g = -1 := by
  cases d
  · exact .inl rfl
  · rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [χ_true, h]

/-! ## Gaussian level -/

lemma four : bettiRoot 4 = iQbar := by
  apply qbarComplex.injective
  change qbarComplex (bettiRoot 4) = qbarComplex iQbar
  rw [bettiRoot_complex, qbarComplex_iQbar]
  refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
  push_cast
  ring

lemma level_four : ζ ∈ level 4 ↔ ζ = iQbar ∨ ζ = -iQbar := by
  have h : iQbar ∈ level 4 := (level_iff (by decide)).mpr iQbar_isPrimitiveRoot
  constructor
  · intro hz
    have e := labelled (by decide) hz
    rw [four, gal_iQbar] at e
    rcases Int.units_eq_one_or (gaussChar (label 4 ζ)) with hg|hg
    · exact .inl (by simpa [hg] using e.symm)
    · exact .inr (by simpa [hg] using e.symm)
  · rintro (rfl | rfl)
    · exact h
    · rw [← qbarConj_iQbar]
      exact level_map (by decide) h _

lemma sum_four {M : Type*} [AddCommMonoid M] (f : Ω → M) :
    ∑ ζ ∈ level 4, f ζ = f iQbar + f (-iQbar) := by
  classical
  have : level 4 = {iQbar, -iQbar} := by ext; simp [level_four]
  rw [this, sum_pair (Ne.symm (neg_ne_self.mpr iQbar_ne_zero))]

lemma four_old (hp : ¬ p.val ∣ 4) (h : ζ ∈ level 4) :
    ζ ^ p.val = (ZMod.χ₄ p.val) * ζ := by
  have e : (ratPlace p).arithFrob ζ = ζ ^ p.val :=
    (cycMod_unique_nat _ ((level_iff (by decide)).mp h) _).mp
      (cycMod_arithFrob (ratPlace p) hp)
  have ne : p.val ≠ 2 := fun he => hp (by rw [he]; decide)
  rw [← e, ← show (gaussChar (ratPlace p).arithFrob).val = ZMod.χ₄ p.val
    from gaussChar_arithFrob (ratPlace p) ne]
  rcases level_four.mp h with rfl|rfl <;> simp [gal_iQbar]

/-! ## Weight -/

/-- Generator in the χ-component. -/
def seed (d : Bool) : Ω := if d then -iQbar else 1

lemma seed_eq (d : Bool) : seed d = if d then -iQbar else 1 := by rfl

/-- Galois equivariant weight on `level (tower p d n)`. -/
def flag (p : Primes) (d : Bool) (n : ℕ) (ζ : Ω) : Ω :=
  if d then -(ζ ^ (p.val ^ n)) else 1

lemma flag_false (p : Primes) (n : ℕ) (ζ : Ω) : flag p false n ζ = 1 := by rfl

lemma flag_zero (p : Primes) (ζ : Ω) : flag p true 0 ζ = -ζ := by simp [flag]

lemma flag_next (n : ℕ) (ζ : Ω) :
    flag p d (n+1) ζ = flag p d n (ζ ^ p.val) := by
  rw [flag, flag, pow_succ', pow_mul]

lemma flag_galois (g : ΓQ) (ζ : Ω) : g (flag p d n ζ) = flag p d n (g ζ) := by
  rw [flag, flag]
  split <;> simp

lemma flag_eq (h : ζ ∈ level (tower p d n)) :
    flag p d n ζ = χ d (label (tower p d n) ζ) * seed d := by
  cases d
  · simp [flag, χ_false, seed]
  have e : bettiRoot (tower p true n) ^ (p.val ^ n) = iQbar := by
    change bettiRoot (_ * 4) ^ _ = _
    rw [Nat.mul_comm, bettiRoot_mul_pow _ _ (pow_ne_zero _ p.prop.ne_zero), four]
  rw [flag, seed, _root_.ite_eq_left rfl, _root_.ite_eq_left rfl, χ_true, mul_neg, ← zsmul_eq_mul, ← gal_iQbar,
    ← e, map_pow, labelled pos h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
