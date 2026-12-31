module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Form
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Uniform expression closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
open LatticeModifications PIT Supply
open scoped Ac

structure World where
  B : Bench
  R : Graded B.N Grade
  x : Smith R

abbrev Obj := ∀ w : World, w.B.N

abbrev CarFam (g : Grade) (X Y : Obj) :=
  ∀ w : World, Car w.R w.B.A g (X w) (Y w)

abbrev mul (X Y : Obj) : Obj :=
  fun w => X w ⊗ₒ Y w

abbrev obj (a : Asset) : Obj := fun w => w.x.obj a

abbrev Fits (a : Asset) (X : Obj) := X = obj a

variable {a b c : Asset} {P : Set Tokens} {g h k : Grade}
variable {X Y Z : Obj}

/-- Expressible by a single formula across all worlds. -/
inductive Built (P : Set Tokens) (a b : Asset) {g : Grade} :
    {X Y : Obj} → CarFam g X Y → Prop
  | mk (t : Form P g a b) : Built P a b (fun w => w.x.eval t)

def Built.Term (P : Set Tokens) (a b : Asset) {g : Grade}
    (f : CarFam g (obj a) (obj b)) : Prop :=
  ∃ t : Form P g a b, f = fun w => w.x.eval t

lemma Built.term {f : CarFam g (obj a) (obj b)} (h : Built P a b f) :
    Term P a b f := by
  cases h; exact ⟨_, rfl⟩

lemma Fits.mul (x : Fits a X) (y : Fits b Y) : Fits (a.mul b) (mul X Y) := by
  subst X Y; rfl

namespace Built

variable {f f' : CarFam g X Y}

lemma src (hf : Built P a b f) : Fits a X := by
  cases hf; rfl

lemma dst (hf : Built P a b f) : Fits b Y := by
  cases hf; rfl

lemma cong (hf : Built P a b f) (h : ∀ w, f' w = f w) :
    Built P a b f' :=
  funext h ▸ hf

lemma regrade (hf : Built P a b f) (e : g = h) :
    Built P a b (fun w => (f w).regrade e) := by
  subst h; exact hf

lemma id (x : Fits a X) :
    Built P a a (fun w => Car.pure _ _ (aid (w.B.F.obj (X w)))) := by
  subst X
  exact .mk (.id _)

lemma zero (x : Fits a X) (y : Fits b Y) :
    Built (X := X) (Y := Y) (g := g) P a b (fun _ => 0) := by
  subst X Y; exact .mk .zero

lemma add (hf : Built P a b f) (hf' : Built P a b f') :
    Built P a b (fun w => f w + f' w) := by
  obtain ⟨t⟩ := hf
  obtain ⟨t', rfl⟩ := hf'.term
  exact .mk (.add t t')

lemma smul (hf : Built P a b f) (q : ℚ) :
    Built P a b (fun w => q • f w) := by
  obtain ⟨t⟩ := hf; exact .mk (.smul q t)

lemma seq {m : CarFam h Y Z} (hf : Built P a b f)
    (hm : Built P b c m) (e : g + h = k) :
    Built P a c (fun w => (f w).thenTo (m w) e) := by
  obtain ⟨t⟩ := hf
  obtain ⟨s⟩ := hm
  exact .mk (.seq t s e)

lemma wl (hf : Built P a b f) (z : Fits c Z) :
    Built P (c.mul a) (c.mul b) (fun w => (f w).whiskL (Z w)) := by
  subst Z; obtain ⟨t⟩ := hf; exact .mk (.wl _ t)

lemma wr (hf : Built P a b f) (z : Fits c Z) :
    Built P (a.mul c) (b.mul c) (fun w => (f w).whiskR (Z w)) := by
  subst Z; obtain ⟨t⟩ := hf; exact .mk (.wr t _)

lemma sum {T : Type*} {m : T → CarFam g X Y} (s : Finset T)
    (x : Fits a X) (y : Fits b Y)
    (hm : ∀ t, Built P a b (m t)) :
    Built P a b (fun w => ∑ t ∈ s, m t w) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero x y
  | @insert t _ ht ih =>
    simp only [Finset.sum_insert ht]
    exact (hm t).add ih

end Built

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
