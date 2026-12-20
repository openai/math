module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape

/-!
# Choosing sections of shapes within closed constraints

Used for strictification and for simultaneous choices in families.
We build the shape of families over the same object which satisfy
a relation closed under constructors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Shape

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]

section
variable (S : C.Shape)

/-- A predicate on labels is closed if preserved by all constructors. -/
structure Closed (P : S.Lab → Prop) : Prop where
  zero : P S.zero
  one : P 1
  plus {a b} : P a → P b → P (S.plus a b)
  mul {a b} : P a → P b → P (a*b)
  tag {a} : P a → ∀ r, P (S.tag a r)
  sub {a} : P a → ∀ u, P (S.sub a u)
  quot {a} : P a → ∀ u, P (S.quot a u)

namespace Closed
variable {S}
theorem all {ι : Sort*} {P : ι → S.Lab → Prop} (h : ∀ i, S.Closed (P i)) :
    S.Closed (fun a => ∀ i, P i a) where
  zero i := (h i).zero
  one i := (h i).one
  plus a b i := (h i).plus (a i) (b i)
  mul a b i := (h i).mul (a i) (b i)
  tag a r i := (h i).tag (a i) r
  sub a u i := (h i).sub (a i) u
  quot a u i := (h i).quot (a i) u

theorem and {P Q : S.Lab → Prop} (p : S.Closed P) (q : S.Closed Q) :
    S.Closed (fun a => P a ∧ Q a) where
  zero := ⟨p.zero, q.zero⟩
  one := ⟨p.one, q.one⟩
  plus a b := ⟨p.plus a.1 b.1, q.plus a.2 b.2⟩
  mul a b := ⟨p.mul a.1 b.1, q.mul a.2 b.2⟩
  tag a r := ⟨p.tag a.1 r, q.tag a.2 r⟩
  sub a u := ⟨p.sub a.1 u, q.sub a.2 u⟩
  quot a u := ⟨p.quot a.1 u, q.quot a.2 u⟩

theorem top (S : C.Shape) : S.Closed (fun _ => True) := by
  constructor <;> intros <;> trivial
end Closed
end

section
variable {I : Type 1} (S : I → C.Shape)

/-- A closed constraint on families, indexed by object. Here
the relation is responsible for implying well-typing as well. -/
structure FamilyClosed (P : C.Ob → (∀ i, (S i).Lab) → Prop) : Prop where
  obj {X a} : P X a → ∀ i, (S i).obj (a i) = X
  zero : P 0 (fun i => (S i).zero)
  one : P 1 (fun _ => 1)
  plus {X Y a b} : P X a → P Y b → P (X ⊞ Y) (fun i => (S i).plus (a i) (b i))
  mul {X Y a b} : P X a → P Y b → P (X*Y) (fun i => a i * b i)
  tag {X a} : P X a → ∀ r, P (X.tag r) (fun i => (S i).tag (a i) r)
  sub {X a} : P X a → ∀ u, P (X.sub u) (fun i => (S i).sub (a i) u)
  quot {X a} : P X a → ∀ u, P (X.quot u) (fun i => (S i).quot (a i) u)

namespace FamilyClosed
variable {S} {P : C.Ob → (∀ i, (S i).Lab) → Prop} (h : FamilyClosed S P)

private structure Fam (h : FamilyClosed S P) where
  obj : C.Ob
  lab : ∀ i, (S i).Lab
  sat : P obj lab

section
variable [Nonempty I]

private theorem fam_ext {a b : Fam h} (e : ∀ i, a.lab i = b.lab i) : a = b := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have : a.obj = b.obj := by rw [← h.obj a.sat i, ← h.obj b.sat i, e]
  cases a; cases b
  exact Fam.mk.injEq .. |>.mpr ⟨this, funext e⟩

private instance : Monoid (Fam h) where
  one := ⟨1, fun _ => 1, h.one⟩
  mul a b := ⟨_, _, h.mul a.sat b.sat⟩
  one_mul a := fam_ext h fun i => one_mul (a.lab i)
  mul_one a := fam_ext h fun i => mul_one (a.lab i)
  mul_assoc a b c := fam_ext h fun i => mul_assoc (a.lab i) (b.lab i) (c.lab i)

private def shape : C.Shape where
  Lab := Fam h
  obj := Fam.obj
  zero := ⟨_, _, h.zero⟩
  plus a b := ⟨_, _, h.plus a.sat b.sat⟩
  tag a r := ⟨_, _, h.tag a.sat r⟩
  sub a u := ⟨_, _, h.sub a.sat u⟩
  quot a u := ⟨_, _, h.quot a.sat u⟩
  obj_one := rfl
  obj_mul _ _ := rfl
  obj_zero := rfl
  obj_plus _ _ := rfl
  obj_tag _ _ := rfl
  obj_sub _ _ := rfl
  obj_quot _ _ := rfl
  eq_zero a e := fam_ext h fun i => (S i).eq_zero _ ((h.obj a.sat i).trans e)
  commute_tag a b _ _ e := fam_ext h fun i => (S i).commute_tag (a.lab i) (b.lab i) e
  sub_inf a u := fam_ext h fun i => by
    have t := (S i).sub_inf (a.lab i) u
    rw [h.obj a.sat i] at t
    exact t
  quot_inf a u := fam_ext h fun i => by
    have t := (S i).quot_inf (a.lab i) u
    rw [h.obj a.sat i] at t
    exact t
  sub_full a := fam_ext h fun i => by
    have t := (S i).sub_full (a.lab i)
    rw [h.obj a.sat i] at t
    exact t
  quot_bot a := fam_ext h fun i => (S i).quot_bot (a.lab i)

end

include h in
theorem exists_sections [C.FreeShape] (surj : ∀ X, ∃ a, P X a) :
    ∃ l : ∀ i, C.Ob → (S i).Lab, (∀ i, (S i).IsSection (l i)) ∧
      ∀ X, P X (fun i => l i X) := by
  cases isEmpty_or_nonempty I
  · choose a ha using surj
    exact ⟨fun i X => a X i, fun i => isEmptyElim i, ha⟩
  have e : Function.Surjective h.shape.obj := by
    intro X
    obtain ⟨a, s⟩ := surj X
    exact ⟨⟨_, _, s⟩, rfl⟩
  obtain ⟨l, k⟩ := FreeShape.split h.shape e
  let proj (i : I) (a : Fam h) := a.lab i
  refine ⟨fun i X => proj i (l X), fun i => {
    obj := fun X => (h.obj (Fam.sat (l X)) i).trans (k.obj X)
    one := congrArg (proj i) k.one
    zero := congrArg (proj i) k.zero
    plus := fun X Y => congrArg (proj i) (k.plus X Y)
    mul := fun X Y => congrArg (proj i) (k.mul X Y)
    tag := fun X r => congrArg (proj i) (k.tag X r)
    sub := fun X u => congrArg (proj i) (k.sub X u)
    quot := fun X u => congrArg (proj i) (k.quot X u)
  }, ?_⟩
  intro X
  exact (congrArg (fun Y => P Y (Fam.lab (l X))) (k.obj X)).mp (Fam.sat (l X))
end FamilyClosed
end

theorem Closed.familyClosed {I : Type 1} {S : I → C.Shape}
    {P : ∀ i, (S i).Lab → Prop} (h : ∀ i, (S i).Closed (P i)) :
    FamilyClosed S (fun X a => ∀ i, (S i).obj (a i) = X ∧ P i (a i)) where
  obj a i := (a i).1
  zero i := ⟨(S i).obj_zero, (h i).zero⟩
  one i := ⟨(S i).obj_one, (h i).one⟩
  plus a b i :=
    ⟨by rw [obj_plus, (a i).1, (b i).1], (h i).plus (a i).2 (b i).2⟩
  mul a b i :=
    ⟨by rw [obj_mul, (a i).1, (b i).1], (h i).mul (a i).2 (b i).2⟩
  tag a r i := ⟨by rw [obj_tag, (a i).1], (h i).tag (a i).2 r⟩
  sub a u i := ⟨by rw [obj_sub, (a i).1], (h i).sub (a i).2 u⟩
  quot a u i := ⟨by rw [obj_quot, (a i).1], (h i).quot (a i).2 u⟩

theorem Closed.exists_section [C.FreeShape] {S : C.Shape} {P : S.Lab → Prop}
    (h : S.Closed P) (surj : ∀ X, ∃ a, S.obj a = X ∧ P a) :
    ∃ l, S.IsSection l ∧ ∀ X, P (l X) := by
  have k := Closed.familyClosed (I := PUnit) (S := fun _ => S)
    (P := fun _ => P) (fun _ => h)
  obtain ⟨l, s, p⟩ := k.exists_sections (fun X => by
    obtain ⟨a, e⟩ := surj X
    exact ⟨fun _ => a, fun _ => e⟩)
  exact ⟨_, s ⟨⟩, fun X => (p X ⟨⟩).2⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Shape
