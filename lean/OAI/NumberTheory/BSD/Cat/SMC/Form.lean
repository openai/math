module
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.NumberTheory.BSD.Cat.SMC

/-!
# Formal tensor expressions and wirings

`Form α` is syntax in variables `α`, including n-ary nodes.
`Form.Path t u` is syntax for the structural isos from `t` to `u`.
Instantiate at any assignment by `eval`.

Existence criterion: equality of bags of variables. Thus `rewire` gives
the desired structural iso given *only* endpoints and that certificate.
For uniqueness/coherence later, give wires distinct tags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat
open SMC SMC.Obj

universe u

inductive Form (α : Type u)
  | var : α → Form α
  | unit : Form α
  | tens : Form α → Form α → Form α
  | pack {n : ℕ} : (Fin n → Form α) → Form α

namespace Form

variable {α : Type u} {ι : Type*} [Finite ι]

def tensor (t : ι → Form α) : Form α :=
  pack fun i => t (enumFin ι i)

/-- Multiset of variables. -/
def bag : Form α → Multiset α
  | var a => {a}
  | unit => 0
  | tens t u => t.bag + u.bag
  | pack t => ∑ i, (t i).bag

@[simp] theorem bag_var (a : α) : (var a).bag = {a} := rfl
@[simp] theorem bag_unit : (unit : Form α).bag = 0 := rfl
@[simp] theorem bag_tens (t u : Form α) : (t.tens u).bag = t.bag + u.bag := rfl
@[simp] theorem bag_pack {n : ℕ} (t : Fin n → Form α) :
    (pack t).bag = ∑ i, (t i).bag := rfl

@[simp] theorem bag_tensor {ι : Type*} [Fintype ι] (t : ι → Form α) :
    (tensor t).bag = ∑ i, (t i).bag :=
  Equiv.sum_comp (enumFin ι) (fun i => (t i).bag)

/-- Formal structural isomorphisms. -/
inductive Path : Form α → Form α → Type u
  | refl (t) : Path t t
  | symm {t u} : Path t u → Path u t
  | trans {t u v} : Path t u → Path u v → Path t v
  | tens {t t' u u'} : Path t t' → Path u u' → Path (t.tens u) (t'.tens u')
  | assoc (t u v : Form α) : Path ((t.tens u).tens v) (t.tens (u.tens v))
  | braid (t u : Form α) : Path (t.tens u) (u.tens t)
  | unitLeft (t) : Path (unit.tens t) t
  | unitRight (t : Form α) : Path (t.tens unit) t
  | packZero (t : Fin 0 → Form α) : Path (pack t) unit
  | packSucc {n : ℕ} (t : Fin (n+1) → Form α) :
    Path (pack t) ((t 0).tens (pack (fun i => t i.succ)))

variable {t u : Form α}

theorem Path.bag_eq (p : Path t u) : t.bag = u.bag := by
  induction p with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | tens _ _ h h' => simp [h,h']
  | assoc => simp [add_assoc]
  | braid => simp [add_comm]
  | unitLeft | unitRight | packZero => simp
  | packSucc => simp [Fin.sum_univ_succ]

namespace Existence

def relation (α : Type u) : Setoid (Form α) where
  r t u := Nonempty (Path t u)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨p⟩ => ⟨.symm p⟩,
    fun ⟨p⟩ ⟨q⟩ => ⟨.trans p q⟩⟩

def Q (α : Type u) := Quotient (relation α)

def q (t : Form α) : Q α := Quotient.mk _ t

theorem eq (p : Path t u) : q t = q u := Quotient.sound (s := relation α) ⟨p⟩

instance : Zero (Q α) where
  zero := q unit
instance : Add (Q α) where
  add := Quotient.lift₂ (fun t u => q (t.tens u)) (by
    rintro _ _ _ _ ⟨p⟩ ⟨r⟩; exact eq (p.tens r))

instance : AddCommMonoid (Q α) where
  nsmul := nsmulRec
  zero_add x := Quotient.inductionOn x (fun _ => eq (.unitLeft _))
  add_zero x := Quotient.inductionOn x (fun _ => eq (.unitRight _))
  add_comm x y := Quotient.inductionOn₂ x y (fun _ _ => eq (.braid _ _))
  add_assoc x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => eq (.assoc _ _ _))

def parse : Multiset α →+ Q α where
  toFun m := (m.map fun a => q (var a)).sum
  map_zero' := by simp
  map_add' _ _ := by simp

theorem q_pack {n : ℕ} (x : Fin n → Form α) : q (pack x) = ∑ i, q (x i) := by
  induction n with
  | zero => simp; exact eq (.packZero x)
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => x i.succ)]
    exact eq (.packSucc x)

theorem q_eq (t : Form α) : q t = parse t.bag := by
  induction t with
  | var => simp [parse]
  | unit => rw [bag_unit, map_zero]; rfl
  | tens t u ht hu =>
    rw [bag_tens, map_add, ← ht, ← hu]; rfl
  | pack _ h => simp [q_pack, h]

end Existence
open Existence in
theorem path_nonempty (h : t.bag = u.bag) : Nonempty (Path t u) :=
  Quotient.exact (s := relation α) (show q t = q u by rw [q_eq, q_eq, h])

def path (t u : Form α) (h : t.bag = u.bag) : Path t u :=
  (path_nonempty h).some

section Eval
variable {C : SMC} [C.Tensor] (X : α → C.Obj)

@[implicit_reducible] def eval (t : Form α) : C.Obj :=
  Form.rec X C.unit (fun _ _ => Obj.tens) (fun _ => Obj.pack) t

def Path.eval (p : Path t u) : t.eval X ≅ˢ u.eval X :=
  Path.rec (motive := fun t u _ => t.eval X ≅ˢ u.eval X)
    (fun _ => .refl _)
    (fun _ e => e.symm)
    (fun _ _ d e => d.trans e)
    (fun _ _ d e => d.tens e)
    (fun t u v => Obj.assoc (t.eval X) (u.eval X) (v.eval X))
    (fun t u => Obj.braid (t.eval X) (u.eval X))
    (fun t => Obj.unitLeft (t.eval X))
    (fun t => Obj.unitRight (t.eval X))
    (fun t => Obj.packZero (fun i => (t i).eval X))
    (fun t => Obj.packSucc (fun i => (t i).eval X))
    p

def rewire (t u : Form α) (h : t.bag = u.bag) : t.eval X ≅ˢ u.eval X :=
  (path t u h).eval X

end Eval

end Form
end OAI.NumberTheory.BSD.Cat
