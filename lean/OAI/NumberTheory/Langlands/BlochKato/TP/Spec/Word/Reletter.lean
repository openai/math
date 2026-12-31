module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word

/-!
# Map letters in a word
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word

variable {T S : Type*} (f : T → S)

@[simp]
def reletter : Word T → Word S
  | atom t => atom (f t)
  | int n => int n
  | add p q => add (reletter p) (reletter q)
  | mul p q => mul (reletter p) (reletter q)

lemma eval_reletter {R : Type*} [Ring R] (v : S → R) (q : Word T) :
    (q.reletter f).eval v = q.eval (v ∘ f) := by
  induction q <;> simp [*]

lemma vars_reletter (q : Word T) :
    (q.reletter f).vars = q.vars.map f := by
  induction q <;> simp [*]

lemma reletter_diff (p q : Word T) :
    (p.diff q).reletter f = (p.reletter f).diff (q.reletter f) := rfl

lemma reletter_termsSum (ps : List (Word T)) :
    (termsSum ps).reletter f = termsSum (ps.map (reletter f)) := by
  induction ps with
  | nil => rfl
  | cons => simp [termsSum_cons, *]

lemma reletter_bilinear (l : List (T × T)) :
    (bilinear l).reletter f = bilinear (l.map (Prod.map f f)) := by
  simp [bilinear, reletter_termsSum, Function.comp_def, Prod.map]

lemma reletter_comp {σ : Type*} (g : S → σ) (q : Word T) :
    (q.reletter f).reletter g = q.reletter (g ∘ f) := by
  induction q <;> simp [*]

lemma reletter_id (q : Word T) : q.reletter id = q := by
  induction q <;> simp [*]

lemma reletter_congr (q : Word T) {f g : T → S} (h : ∀ t ∈ q.vars, f t = g t) :
    q.reletter f = q.reletter g := by
  induction q with
  | atom t => exact congrArg atom (h t (by simp))
  | int => rfl
  | add p q hp hq =>
    simp only [vars, List.forall_mem_append] at h
    exact congrArg₂ add (hp h.1) (hq h.2)
  | mul p q hp hq =>
    simp only [vars, List.forall_mem_append] at h
    exact congrArg₂ mul (hp h.1) (hq h.2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word
