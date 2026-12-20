module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape
import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Free shape on generators

Take formal terms, identifying those with the same value in every
test shape over C (with chosen values of the generators). This is
initial by construction; here we prove the resulting projectivity.
Any choice of lifts for the generators extends to a section.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Shape

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]
variable {ι : Type 1}

public structure IsHom (S T : C.Shape) (p : S.Lab → T.Lab) : Prop where
  obj (a) : T.obj (p a) = S.obj a
  one : p 1 = 1
  mul (a b) : p (a*b) = p a * p b
  zero : p S.zero = T.zero
  plus (a b) : p (S.plus a b) = T.plus (p a) (p b)
  tag (a r) : p (S.tag a r) = T.tag (p a) r
  sub (a u) : p (S.sub a u) = T.sub (p a) u
  quot (a u) : p (S.quot a u) = T.quot (p a) u

public structure Projective (T : C.Shape) (gen : ι → T.Lab) : Prop where
  lift (S : C.Shape) (p : S.Lab → T.Lab) (l : ι → S.Lab) :
    S.IsHom T p → (∀ i, p (l i) = gen i) →
    ∃ f, T.IsHom S f ∧ (∀ a, p (f a) = a) ∧ ∀ i, f (gen i) = l i

namespace TermModel

inductive Word (C : Sheet) (ι : Type 1)
  | gen : ι → Word C ι
  | one
  | mul : Word C ι → Word C ι → Word C ι
  | zero
  | plus : Word C ι → Word C ι → Word C ι
  | tag : Word C ι → ℝ → Word C ι
  | sub : Word C ι → C.Cut → Word C ι
  | quot : Word C ι → C.Cut → Word C ι

structure Test (g : ι → C.Ob) where
  S : C.Shape
  val : ι → S.Lab
  obj (i) : S.obj (val i) = g i

variable {g : ι → C.Ob} (t : Test g)

def eval : Word C ι → t.S.Lab
  | .gen i => t.val i
  | .one => 1
  | .mul a b => eval a * eval b
  | .zero => t.S.zero
  | .plus a b => t.S.plus (eval a) (eval b)
  | .tag a r => t.S.tag (eval a) r
  | .sub a u => t.S.sub (eval a) u
  | .quot a u => t.S.quot (eval a) u

theorem obj_eval (s : Test g) (a : Word C ι) :
    t.S.obj (eval t a) = s.S.obj (eval s a) := by
  induction a <;> simp [eval, Test.obj, obj_one, obj_mul, obj_zero, obj_plus,
    obj_tag, obj_sub, obj_quot, *]

def Q (g : ι → C.Ob) := Quot (fun a b => ∀ t : Test g, eval t a = eval t b)

def cl (g : ι → C.Ob) (a : Word C ι) : Q g := Quot.mk _ a

def read : Q g → t.S.Lab := Quot.lift (eval t) (fun _ _ h => h t)

theorem ext {a b : Q g} (h : ∀ t : Test g, read t a = read t b) : a = b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  exact Quot.sound h

instance : One (Q g) := ⟨cl g .one⟩

instance : Mul (Q g) :=
  ⟨Quot.map₂ Word.mul (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])⟩

def zero (g : ι → C.Ob) : Q g := cl g .zero

def plus : Q g → Q g → Q g :=
  Quot.map₂ Word.plus (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])

def tag (a : Q g) (r : ℝ) : Q g :=
  Quot.map (fun b => b.tag r) (fun _ _ h t => by rw [eval, eval, h t]) a

def sub (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.sub u) (fun _ _ h t => by rw [eval, eval, h t]) a

def quot (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.quot u) (fun _ _ h t => by rw [eval, eval, h t]) a

variable (a b : Q g)

theorem read_one : read t 1 = 1 := rfl

theorem read_mul : read t (a*b) = read t a * read t b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_zero : read t (zero g) = t.S.zero := rfl

theorem read_plus : read t (plus a b) = t.S.plus (read t a) (read t b) := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_tag (r) : read t (tag a r) = t.S.tag (read t a) r := by
  induction a using Quot.inductionOn; rfl

theorem read_sub (u) : read t (sub a u) = t.S.sub (read t a) u := by
  induction a using Quot.inductionOn; rfl

theorem read_quot (u) : read t (quot a u) = t.S.quot (read t a) u := by
  induction a using Quot.inductionOn; rfl

instance : Monoid (Q g) where
  one_mul _ := ext (fun t => by rw [read_mul, read_one, one_mul])
  mul_one _ := ext (fun t => by rw [read_mul, read_one, mul_one])
  mul_assoc _ _ _ := ext (fun t => by simp only [read_mul, mul_assoc])

variable [C.StrictZero]

def base (g : ι → C.Ob) : Test g where
  S := {
    Lab := C.Ob
    obj X := X
    zero := 0
    plus X Y := X ⊞ Y
    tag := Ob.tag
    sub := Ob.sub
    quot := Ob.quot
    obj_one := rfl
    obj_mul _ _ := rfl
    obj_zero := rfl
    obj_plus _ _ := rfl
    obj_tag _ _ := rfl
    obj_sub _ _ := rfl
    obj_quot _ _ := rfl
    eq_zero _ h := h
    commute_tag X Y _ _ h := (Ob.tag_apart X Y h).commute
    sub_inf := Ob.sub_inf
    quot_inf := Ob.quot_inf
    sub_full X := Ob.sub_full X
    quot_bot X := Ob.quot_bot X
  }
  val := g
  obj _ := rfl

def obj : C.Ob := read (base g) a

theorem obj_read : t.S.obj (read t a) = obj a := by
  induction a using Quot.inductionOn
  exact obj_eval t (base g) _

def shape (g : ι → C.Ob) : C.Shape where
  Lab := Q g
  obj a := TermModel.obj a
  zero := zero g
  plus := plus
  tag := tag
  sub := sub
  quot := quot
  obj_one := rfl
  obj_mul := read_mul (base g)
  obj_zero := rfl
  obj_plus := read_plus (base g)
  obj_tag := read_tag (base g)
  obj_sub := read_sub (base g)
  obj_quot := read_quot (base g)
  eq_zero _ h := ext (fun t => t.S.eq_zero _ ((obj_read t _).trans h))
  commute_tag a b _ _ h := by
    apply ext
    intro t
    simp only [read_mul, read_tag]
    exact (t.S.commute_tag _ _ h).eq
  sub_inf _ _ := ext (fun t => by rw [read_sub, read_sub, ← obj_read t, sub_inf])
  quot_inf _ _ := ext (fun t => by rw [read_quot, read_quot, ← obj_read t, quot_inf])
  sub_full _ := ext (fun t => by rw [read_sub, ← obj_read t, sub_full])
  quot_bot _ := ext (fun _ => by rw [read_quot, quot_bot])

theorem isHom : (shape g).IsHom t.S (read t) :=
  ⟨fun a => obj_read t a, read_one t, read_mul t, read_zero t, read_plus t,
    read_tag t, read_sub t, read_quot t⟩

theorem read_section (p : t.S.Lab → (shape g).Lab) (hp : t.S.IsHom (shape g) p)
    (hl : ∀ i, p (t.val i) = cl g (.gen i)) :
    p (read t a) = a := by
  induction a using Quot.inductionOn with
  | _ w =>
    change p (eval t w) = cl g w
    induction w <;>
      simp only [eval, hp.one, hp.mul, hp.zero, hp.plus, hp.tag, hp.sub, hp.quot, *] <;>
      rfl

end TermModel

open TermModel in
public theorem exists_projective [C.StrictZero] (g : ι → C.Ob) :
    ∃ (S : C.Shape) (gen : ι → S.Lab), (∀ i, S.obj (gen i) = g i) ∧ S.Projective gen := by
  refine ⟨shape g, fun i => cl g (.gen i), fun _ => rfl, ⟨?_⟩⟩
  intro S p l hp hl
  have h (i : ι) : S.obj (l i) = g i := by rw [← hp.obj, hl]; rfl
  let t : Test g := ⟨S, l, h⟩
  exact ⟨read t, isHom t, fun a => read_section t a p hp hl, fun _ => rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Shape
