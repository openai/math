module

public import OAI.AlgebraicGeometry.Langlands.ExteriorWordBasis

/-!
Bidegree multipliers in the exterior algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade

open scoped ComplexConjugate
variable {n m : ℕ}

/-- Multiply each bidegree (p,q) by f p q. -/
def paint (f : ℕ → ℕ → ℂ) : Blade n →ₗ[ℂ] Blade n :=
  (basis n).constr ℂ fun w => f w.p w.q • word w

lemma paint_word (f : ℕ → ℕ → ℂ) (w : Word n) :
    paint f (word w) = f w.p w.q • word w := by
  conv_lhs => rw [paint, ← basis_apply w, Module.Basis.constr_basis]

lemma coeff_paint (f : ℕ → ℕ → ℂ) (w : Word n) (a) :
    coeff w (paint f a) = f w.p w.q * coeff w a := by
  induction a using induction_word with
  | add _ _ h g => simp only [map_add, h, g, mul_add]
  | smul _ _ h => simp only [map_smul, h, smul_eq_mul]; exact mul_left_comm ..
  | word u =>
    rw [paint_word, map_smul, coeff_word]
    split
    · subst u
      rfl
    · simp

lemma paint_one (f : ℕ → ℕ → ℂ) :
    paint f (1 : Blade n) = f 0 0 • 1 := by
  rw [← word_e, paint_word]
  simp [Word.p, Word.q, Letter.p, Letter.q]

lemma paint_paint (f g : ℕ → ℕ → ℂ) (a : Blade n) :
    paint f (paint g a) = paint (fun p q => f p q * g p q) a :=
  ext fun _ => by rw [coeff_paint, coeff_paint, coeff_paint, mul_assoc]

lemma paint_const (r : ℂ) (a : Blade n) : paint (fun _ _ => r) a = r • a :=
  ext fun _ => by rw [coeff_paint, map_smul, smul_eq_mul]

lemma paint_cc (f : ℕ → ℕ → ℂ) (a : Blade n) :
    paint f (cc a) = cc (paint (fun p q => conj (f q p)) a) := by
  induction a using induction_word with
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, cc_smul, h]
  | word w => simp [cc_word, paint_word, cc_smul, Word.p_cc, Word.q_cc]

lemma paint_dz_mul (f : ℕ → ℕ → ℂ) (i : Fin n) (a : Blade n) :
    paint f (dz i * a) = dz i * paint (fun p q => f (p+1) q) a := by
  induction a using induction_word with
  | add _ _ h g => simp only [map_add, mul_add, h, g]
  | smul _ _ h => simp only [map_smul, mul_smul_comm, h]
  | word w =>
    rw [paint_word, mul_smul_comm]
    rcases dz_word i w with h | ⟨r, u, hp, hq, h⟩
    · rw [h, map_zero, smul_zero]
    · rw [h, map_smul, paint_word, hp, hq, smul_comm]

lemma paint_db_mul (f : ℕ → ℕ → ℂ) (i : Fin n) (a : Blade n) :
    paint f (db i * a) = db i * paint (fun p q => f p (q+1)) a := by
  induction a using induction_word with
  | add _ _ h g => simp only [map_add, mul_add, h, g]
  | smul _ _ h => simp only [map_smul, mul_smul_comm, h]
  | word w =>
    rw [paint_word, mul_smul_comm]
    rcases db_word i w with h | ⟨r, u, hp, hq, h⟩
    · rw [h, map_zero, smul_zero]
    · rw [h, map_smul, paint_word, hp, hq, smul_comm]

lemma paint_pull (f : ℕ → ℕ → ℂ) (L : V m →L[ℂ] V n) (a : Blade n) :
    paint f (pull (L.restrictScalars ℝ) a) =
      pull (L.restrictScalars ℝ) (paint f a) := by
  induction a using induction_z generalizing f with
  | one => simp [paint_one]
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | dz i _ h => simp only [map_mul, paint_dz_mul, pull_dz, Finset.sum_mul,
      smul_mul_assoc, map_sum, map_smul, h]
  | db i _ h => simp only [map_mul, paint_db_mul, pull_db, Finset.sum_mul,
      smul_mul_assoc, map_sum, map_smul, h]

lemma paint_mul_word (f : ℕ → ℕ → ℂ) (a : Blade n) (w : Word n) :
    paint f (a * word w) =
      paint (fun p q => f (w.p + p) (w.q + q)) a * word w := by
  induction a using induction_z generalizing f with
  | one => simp [paint_word, paint_one]
  | add _ _ h g => simp only [map_add, add_mul, h, g]
  | smul _ _ h => simp only [map_smul, smul_mul_assoc, h]
  | dz i _ h =>
    rw [mul_assoc, paint_dz_mul, h, paint_dz_mul, mul_assoc]
    simp only [Nat.add_assoc]
  | db i _ h =>
    rw [mul_assoc, paint_db_mul, h, paint_db_mul, mul_assoc]
    simp only [Nat.add_assoc]

lemma flip_word (w : Word n) :
    flip (word w) = (-1 : ℂ) ^ (w.p + w.q) • word w := by
  induction n with
  | zero => simp [word, Word.p, Word.q]
  | succ n ih =>
    obtain ⟨l, w, rfl⟩ := cons_exists w
    have h : flip (shift (word w)) = shift (flip (word w)) := (pull_flip ..).symm
    rw [word_cons, map_mul, flip_slot, h, ih, map_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← pow_add, p_cons, q_cons, add_add_add_comm]

lemma flip_eq (a : Blade n) : flip a = paint (fun p q => (-1)^(p+q)) a := by
  induction a using induction_word with
  | word _ => rw [paint_word, flip_word]
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]

lemma mul_twisted (a b : Blade n) (r : ℂ) (hb : flip b = r • b) :
    a * b = b * paint (fun p q => r^(p+q)) a := by
  have h (a : Blade n) :
      paint (fun p q => r^(p+1+q)) a = r • paint (fun p q => r^(p+q)) a :=
    ext fun _ => by rw [coeff_paint, map_smul, coeff_paint, smul_eq_mul,
      Nat.add_right_comm, pow_succ', mul_assoc]
  have g (a : Blade n) : paint (fun p q => r^(p+(q+1))) a =
      r • paint (fun p q => r^(p+q)) a :=
    ext fun _ => by rw [coeff_paint, map_smul, coeff_paint, smul_eq_mul,
      ← Nat.add_assoc, pow_succ', mul_assoc]
  induction a using induction_z with
  | one => simp [paint_one]
  | add _ _ h g => simp only [map_add, add_mul, mul_add, h, g]
  | smul _ _ h => simp only [map_smul, smul_mul_assoc, mul_smul_comm, h]
  | dz i _ ih =>
    rw [mul_assoc, ih, ← mul_assoc, dz_mul i b, hb, paint_dz_mul, h,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_smul_comm, mul_smul_comm]
  | db i _ ih =>
    rw [mul_assoc, ih, ← mul_assoc, db_mul i b, hb, paint_db_mul, g,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_smul_comm, mul_smul_comm]

/-- Support of allowed bidegrees. -/
def band (n : ℕ) (P : ℕ → ℕ → Prop) : Submodule ℂ (Blade n) where
  carrier := {a | ∀ w, ¬ P w.p w.q → coeff w a = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' h g w hw := by rw [map_add, h w hw, g w hw, add_zero]
  smul_mem' _ _ h w hw := by rw [map_smul, h w hw, smul_zero]

variable {P Q R : ℕ → ℕ → Prop} {a b : Blade n}

lemma mem_band : a ∈ band n P ↔ ∀ w, ¬ P w.p w.q → coeff w a = 0 := Iff.rfl

lemma mem_band' : a ∈ band n P ↔ ∀ f : ℕ → ℕ → ℂ,
    (∀ ⦃p q⦄, P p q → f p q = 0) → paint f a = 0 := by
  classical
  constructor
  · intro h f hf
    apply ext
    intro w
    rw [coeff_paint, map_zero]
    by_cases hw : P w.p w.q
    · rw [hf hw, zero_mul]
    · rw [h w hw, mul_zero]
  · intro h w hw
    let f : ℕ → ℕ → ℂ := fun p q => if P p q then 0 else 1
    have hw' := congrArg (coeff w) (h f (fun _ _ h => ite_eq_left h))
    simpa [coeff_paint, f, hw] using hw'

lemma paint_eq_of_mem_band {f : ℕ → ℕ → ℂ} {r : ℂ}
    (ha : a ∈ band n P) (hf : ∀ ⦃p q⦄, P p q → f p q = r) :
    paint f a = r • a := by
  apply ext
  intro w
  rw [coeff_paint, map_smul, smul_eq_mul]
  by_cases hw : P w.p w.q
  · rw [hf hw]
  · rw [ha w hw, mul_zero, mul_zero]

lemma mul_mem_band (ha : a ∈ band n P) (hb : b ∈ band n Q)
    (h : ∀ ⦃p q p' q'⦄, P p q → Q p' q' → R (p+p') (q+q')) :
    a*b ∈ band n R := by
  rw [mem_band']
  intro f hf
  rw [← sum_word b, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  by_cases hw : Q w.p w.q
  · rw [mul_smul_comm, map_smul, paint_mul_word, (mem_band'.mp ha), zero_mul, smul_zero]
    intro p q hp
    apply hf
    rw [Nat.add_comm w.p, Nat.add_comm w.q]
    exact h hp hw
  · rw [hb w hw, zero_smul, mul_zero, map_zero]

lemma graded_comm {k l : ℕ}
    (ha : a ∈ band n (fun p q => p+q=k))
    (hb : b ∈ band n (fun p q => p+q=l)) :
    a*b = (-1 : ℂ)^(k*l) • (b*a) := by
  rw [mul_twisted a b ((-1)^l), paint_eq_of_mem_band (r := ((-1)^l)^k) ha,
    mul_smul_comm, ← pow_mul, Nat.mul_comm]
  · rintro _ _ rfl; rfl
  · rw [flip_eq]
    apply paint_eq_of_mem_band hb
    rintro _ _ rfl; rfl

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
