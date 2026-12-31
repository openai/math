module

public import OAI.NumberTheory.Langlands.BlochKato.Repeat
public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Thermal readings on repeated registers

For replica transport in SW/SR.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN

variable {A B : Lab finiteKit}

/-- Repeat a temperature pattern on all the 2^n copies. -/
def copies : (n : ℕ) → Tone A → Tone (rep n A)
  | 0, t => t
  | n+1, t => product (copies n t) (copies n t)

lemma Good.copies {t : Tone A} (ht : t.Good) (n) : (copies n t).Good := by
  induction n with
  | zero => exact ht
  | succ n ih => exact Good.product ih ih

lemma copies_full (n) (A : Lab finiteKit) (s) :
    copies n (full A s) = full _ s := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    let B := rep n A
    change product (copies n _) (copies n _) = full (B.prod B) s
    rw [ih]
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c <;> by_cases h' : b = d <;> simp [full, product, h, h']
    · exact fun e => (h' (congrArg Prod.snd e)).elim
    · exact fun e => (h (congrArg Prod.fst e)).elim
    · exact fun e => (h (congrArg Prod.fst e)).elim

@[simp] lemma copies_zero (n) : copies n (0 : Tone A) = 0 := by
  simpa only [full_zero] using copies_full n A 0

lemma copies_smul (n) {c : ℝ} (hc : 0 ≤ c) (t : Tone A) :
    copies n (c • t) = c • copies n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change product (copies n _) (copies n _) = c • product (copies n t) (copies n t)
    rw [ih]
    ext a b
    simp only [product, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rfl
    · rw [mul_max_of_nonneg _ _ hc]

lemma continuous_copies (n) : Continuous (copies (A := A) n) := by
  induction n with
  | zero =>
    change Continuous (fun t : Tone A => t)
    exact continuous_id
  | succ n ih =>
    change Continuous fun t : Tone A => product (copies n t) (copies n t)
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have h (i j : rep n A) : Continuous fun t : Tone A => copies n t i j :=
      continuous_pi_iff.mp (continuous_pi_iff.mp ih i) j
    by_cases hx : a.1 = b.1
    · simpa [product, hx] using h a.2 b.2
    by_cases hy : a.2 = b.2
    · simpa [product, hx, hy] using h a.1 b.1
    simpa [product, hx, hy] using (h a.1 b.1).max (h a.2 b.2)

lemma copies_pull (n) (e : Gate B A) (t : Tone A) :
    copies n (pull e t) = pull ((rep n).gate e) (copies n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f := (rep n).gate e
    change product (copies n _) (copies n _) =
      pull (f.prod f) (product (copies n t) (copies n t))
    rw [ih]
    ext a b
    have h : Function.Injective _ := ((rep n).gate e).injective
    simp [pull, product, f]
    classical
    exact if_congr h.eq_iff.symm rfl (if_congr h.eq_iff.symm rfl rfl)

lemma product_zero_zero : product (0 : Tone A) (0 : Tone B) = 0 := by
  ext a b; simp [product]

lemma product_smul (t : Tone A) (u : Tone B) {c : ℝ} (hc : 0 ≤ c) :
    product (c • t) (c • u) = c • product t u := by
  ext a b
  simp only [product, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rfl
  · rw [mul_max_of_nonneg _ _ hc]

end OAI.NumberTheory.Langlands.BlochKato.Tone
