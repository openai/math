module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mark

/-!
# Archimedean markers over plots

A convenience variant of archMark commuting strictly with plot reindexing.
We use this in batching and descent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β I : Type} {u : α → ℝ} {v : β → ℝ}

open scoped Classical in
def iunary (x : I) (p : Ctrl u Pole) : Twist I (Ctrl u Pole) (Ctrl u Seam) :=
  Twist.rectangle fun y => ⟨fun i => if y = x then p i else 0,
    p.controlled.ite (.const _ 0) (fun _ => y = x)⟩

lemma iunary_eq (x : I) (p : Ctrl u Pole) :
    iunary x p = Twist.unary x p := by
  refine Twist.ext ?_ rfl
  funext y
  apply Ctrl.ext
  funext i
  by_cases h : y = x <;> simp [iunary,Twist.unary,Twist.rectangle,h]

lemma reindex_iunary (x : I) (p : Ctrl u Pole) (r : β → α) (hr : Lin v (u ∘ r)) :
    (iunary x p).reindex r hr = iunary x (Ctrl.reindex r hr p) := rfl

lemma eval_iunary (x : I) (p : Ctrl u Pole) (i) :
    (iunary x p).eval i = Twist.unary x (p i) := rfl

def iheft (x : I) (d : Ctrl u ℝ) : Twist I (Ctrl u Pole) (Ctrl u Seam) :=
  iunary x (heftPole u (.infinite ratInf) d)

lemma iheft_eq (x : I) (d : Ctrl u ℝ) : iheft x d = heft u x d :=
  iunary_eq ..

lemma reindex_iheft (x : I) (d : Ctrl u ℝ) (r : β → α) (hr : Lin v (u ∘ r)) :
    (iheft x d).reindex r hr = iheft x (Ctrl.reindex r hr d) := rfl

lemma eval_iheft (x : I) (d : Ctrl u ℝ) (i) :
    (iheft x d).eval i = Twist.unary x (d i • Pole.H) := rfl

lemma iheft_mono (x : I) : Monotone (iheft x (u := u)) := by
  intro _ _ h
  simp [iheft_eq,h]

def iarch (x : I) (s : Cut (Ctrl u ℝ)) : Cut (Twist I (Ctrl u Pole) (Ctrl u Seam)) :=
  ⟨iheft x s, by rw [iheft_eq]; exact map_nonneg _ s.2⟩

lemma iarch_eq (x : I) (s : Cut (Ctrl u ℝ)) : iarch x s = archMark x s :=
  Subtype.ext (iheft_eq ..)

lemma iarch_add (x : I) (s t : Cut (Ctrl u ℝ)) :
    iarch x (s+t) = iarch x s + iarch x t := by simp [iarch_eq]

lemma iarch_mono (x : I) : Monotone (iarch x (u := u)) :=
  fun a b h => iheft_mono x (show a.val ≤ b.val from h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
