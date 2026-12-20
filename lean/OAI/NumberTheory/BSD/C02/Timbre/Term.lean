module

public import OAI.NumberTheory.RankCircuits.Spectrum.Model

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum

/-- Syntax of expressions in a spectral algebra. -/
inductive Term (S : Scene) (A : Type)
| leaf (a : A)
| add : Term S A → Term S A → Term S A
| mul : Term S A → Term S A → Term S A
| cut (F : Frame S) (U : Set F.M) (h : IsCell U) : Term S A → Term S A

namespace Term

variable {S : Scene} {A B C K α β : Type}

/-- Map the leaf data. -/
def map (f : A → B) : Term S A → Term S B
| .leaf a => .leaf (f a)
| .add v w => .add (v.map f) (w.map f)
| .mul v w => .mul (v.map f) (w.map f)
| .cut F U h w => .cut F U h (w.map f)

lemma map_map (g : B → C) (f : A → B) (w : Term S A) :
    (w.map f).map g = w.map (g ∘ f) := by
  induction w <;> simp [map, *]

@[simp] lemma map_id (w : Term S A) : w.map id = w := by
  induction w <;> simp [map, *]

/-- Leafwise predicate. -/
def All (P : A → Prop) : Term S A → Prop
| .leaf a => P a
| .add v w => v.All P ∧ w.All P
| .mul v w => v.All P ∧ w.All P
| .cut _ _ _ w => w.All P

lemma All.mono {P Q : A → Prop} {w : Term S A} (h : w.All P)
    (hp : ∀ a, P a → Q a) : w.All Q := by
  induction w with
  | leaf => exact hp _ h
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | cut _ _ _ _ ih => exact ih h

lemma all_of_forall {P : A → Prop} (w : Term S A)
    (h : ∀ a, P a) : w.All P := by
  induction w <;> simp [All, *]

lemma all_map (Q : B → Prop) (f : A → B) (w : Term S A) :
    (w.map f).All Q ↔ w.All (Q ∘ f) := by
  induction w <;> simp [map, All, *]

lemma All.map {P : A → Prop} {Q : B → Prop} {w : Term S A} (h : w.All P)
    {f : A → B} (hf : ∀ a, P a → Q (f a)) : (w.map f).All Q :=
  (all_map ..).mpr (h.mono hf)

lemma map_congr {f g : A → B} {w : Term S A} (h : w.All (fun a => f a = g a)) :
    w.map f = w.map g := by
  induction w with
  | leaf => rw [All] at h; rw [map, map, h]
  | add _ _ ih jh | mul _ _ ih jh => rw [map, map, ih h.1, jh h.2]
  | cut _ _ _ _ ih => rw [map, map, ih h]

/-- Reinterpret a symbol word as an expression. -/
def ofWord (f : (α → K) → A) : Word S K α → Term S A
| .leaf a => .leaf (f a)
| .add v w => .add (ofWord f v) (ofWord f w)
| .mul v w => .mul (ofWord f v) (ofWord f w)
| .cut F U h w => .cut F U h (ofWord f w)

lemma all_ofWord (P : A → Prop) (f : (α → K) → A) (w : Word S K α) :
    (ofWord f w).All P ↔ w.All (P ∘ f) := by
  induction w <;> simp [ofWord, All, Word.All, *]

lemma map_ofWord (g : A → B) (f : (α → K) → A) (w : Word S K α) :
    (ofWord f w).map g = ofWord (g ∘ f) w := by
  induction w <;> simp [ofWord, map, *]

lemma ofWord_map (f : (α → K) → A) (x : α → β) (w : Word S K β) :
    ofWord f (w.map x) = ofWord (fun a => f (a ∘ x)) w := by
  induction w <;> simp [Word.map, ofWord, *]

variable [NormedField K]

/-- Interpretation in a spectral model. -/
def eval (M : Model S K) (v : A → M.A) : Term S A → M.A
| .leaf a => v a
| .add w w' => eval M v w + eval M v w'
| .mul w w' => eval M v w * eval M v w'
| .cut F U _ w => M.act.e F U (eval M v w)

lemma eval_map (M : Model S K) (v : B → M.A) (f : A → B) (w : Term S A) :
    (w.map f).eval M v = w.eval M (v ∘ f) := by
  induction w <;> simp [map, eval, *]

lemma eval_congr {M : Model S K} {v v' : A → M.A} {w : Term S A}
    (h : w.All (fun a => v a = v' a)) : w.eval M v = w.eval M v' := by
  induction w with
  | leaf => exact h
  | add _ _ ih jh | mul _ _ ih jh => rw [eval, eval, ih h.1, jh h.2]
  | cut _ _ _ _ ih => rw [eval, eval, ih h]

lemma eval_ofWord {M : Model S K} {v : A → M.A} (f : (α → K) → A)
    (x : M.Symbol α) (h : ∀ a, v (f a) = x.val a) (w : Word S K α) :
    (ofWord f w).eval M v = x.eval w := by
  induction w <;> simp [ofWord, eval, Model.Symbol.eval, *]

end Term

end OAI.NumberTheory.BSD.C02.Timbre
