module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr

/-!
# Words for the script

Some convenience syntax for defining lists of equations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word

variable {T R S : Type*} [Ring R] [Ring S]

lemma via_map (p : Word T) (φ : R →+* S) (f : T → R) :
    φ (p.eval f) = p.eval (φ ∘ f) := by
  induction p <;> simp [*]

lemma via_eq (p : Word T) {f g : T → R} (h : ∀ t ∈ p.vars, f t = g t) :
    p.eval f = p.eval g := by
  induction p with
  | int => rfl
  | atom a => exact h a (by simp)
  | add p q hp hq =>
    exact congrArg₂ (· + ·)
      (hp fun t ht => h t (List.mem_append_left _ ht))
      (hq fun t ht => h t (List.mem_append_right _ ht))
  | mul p q hp hq =>
    exact congrArg₂ (· * ·)
      (hp fun t ht => h t (List.mem_append_left _ ht))
      (hq fun t ht => h t (List.mem_append_right _ ht))

/-- Encode an equation via the difference of its two sides. -/
def diff (p q : Word T) : Word T :=
  add p (mul (int (-1)) q)

lemma eval_diff (f : T → R) (p q : Word T) :
    (diff p q).eval f = p.eval f - q.eval f := by
  simp [diff, sub_eq_add_neg]

lemma eval_diff_zero (f : T → R) (p q : Word T) :
    (diff p q).eval f = 0 ↔ p.eval f = q.eval f := by
  rw [eval_diff, sub_eq_zero]

lemma vars_diff (p q : Word T) : (diff p q).vars = p.vars ++ q.vars := rfl

/-- A syntactic sum. -/
def termsSum (ps : List (Word T)) : Word T :=
  ps.foldr add (int 0)

lemma termsSum_nil : termsSum (T := T) [] = int 0 := rfl
lemma termsSum_cons (p : Word T) (ps : List (Word T)) :
    termsSum (p :: ps) = add p (termsSum ps) := rfl

lemma eval_termsSum (f : T → R) (ps : List (Word T)) :
    (termsSum ps).eval f = (ps.map (eval f)).sum := by
  induction ps with
  | nil => simp [termsSum_nil]
  | cons p ps ih => simp [termsSum_cons, ih]

lemma mem_vars_termsSum {t : T} {ps : List (Word T)} :
    t ∈ (termsSum ps).vars ↔ ∃ p ∈ ps, t ∈ p.vars := by
  induction ps with
  | nil => simp [termsSum_nil]
  | cons p ps ih => simp [termsSum_cons, ih]

lemma vars_termsSum (ps : List (Word T)) :
    (termsSum ps).vars = ps.flatMap vars := by
  induction ps with
  | nil => simp [termsSum_nil]
  | cons p ps ih => simp [termsSum_cons, ih]

/-- Often-used shape for equations that involve passenger letters. -/
def bilinear (l : List (T × T)) : Word T :=
  termsSum (l.map fun p => mul (atom p.1) (atom p.2))

lemma eval_bilinear (f : T → R) (l : List (T × T)) :
    (bilinear l).eval f = (l.map fun p => f p.1 * f p.2).sum := by
  rw [bilinear, eval_termsSum, List.map_map]
  rfl

lemma vars_bilinear (l : List (T × T)) :
    (bilinear l).vars = l.flatMap fun p => [p.1, p.2] := by
  rw [bilinear, vars_termsSum, List.flatMap_map]
  rfl

lemma mem_vars_bilinear {t : T} {l : List (T × T)} :
    t ∈ (bilinear l).vars ↔ ∃ p ∈ l, t = p.1 ∨ t = p.2 := by
  simp [vars_bilinear]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word
