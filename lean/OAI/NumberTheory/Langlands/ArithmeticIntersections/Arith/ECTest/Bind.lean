module

public import Mathlib.Data.Fin.Tuple.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token

/-!
# Binding typed tests

For detecting maps by positive diagrams. A test
is a relation on a finite tuple of tokens. We provide a DSL for binding
values (e.g. objects and arrows) to slots. Preservation/transport
of such tests along a raw map (respecting the basic typing structure)
reduces by simp to ordinary curried conditions about objects and arrows.
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest

open Token
open scoped Ac

variable {R S : Arith}

/-- Well-typed candidate to be a strong map. -/
structure Raw where
  R : Arith
  S : Arith
  obj (s : Side) : s.cat R → s.cat S
  arr (s : Side) {X Y} : Mor X Y → Mor (obj s X) (obj s Y)
  mul (s : Side) {X Y Z} :
    IsoA (X ⊗ₒ Y) Z → IsoA (obj s X ⊗ₒ obj s Y) (obj s Z)
  unit (s : Side) {X} :
    IsoA (tUnit (s.cat R)) X → IsoA (tUnit (s.cat S)) (obj s X)
  fiber {X : R.C} {P : R.G} :
    IsoA (R.η X) P → IsoA (S.η (obj .c X)) (obj .g P)

def Raw.token (d : Raw) : d.R.Token → d.S.Token
  | .obj s x => .obj s (d.obj s x)
  | .arr s f => .arr s (d.arr s f)
  | .mul s i => .mul s (d.mul s i)
  | .unit s i => .unit s (d.unit s i)
  | .fiber i => .fiber (d.fiber i)


@[instance_reducible] def raw (m : Map R S) : Raw where
  R := R
  S := S
  obj s := s.functor m
  arr s _ _ f := (s.functor m).map f
  mul s _ _ _ i := ((s.functor m).mul ..).trans ((s.functor m).iso i)
  unit s _ i := (s.functor m).unit.trans ((s.functor m).iso i)
  fiber i := (m.fiber.app _).trans (m.g.iso i)

theorem raw_token (m : Map R S) : (raw m).token = m.token := by
  funext t; cases t <;> rfl

abbrev Test (R : Arith) (n : ℕ) := (Fin n → R.Token) → Prop

variable {n : ℕ} {b : Prop}

/-- Relating propositions, forward always, backward optionally. -/
structure Transfer (r p q : Prop) : Prop where
  go : p → q
  back : r → q → p

theorem of_iff {p q : Prop} (h : p ↔ q) : Transfer b p q :=
  ⟨h.mp, fun _ => h.mpr⟩

/-- Transport of a test. When b is true we require backward transport
along injective maps as well. -/
def Carries (f : R.Token → S.Token) (b : Prop) (T : Test R n) (U : Test S n) : Prop :=
  ∀ v, Transfer (b ∧ Injective f) (T v) (U (f ∘ v))

def last (p : Prop) : Test R 0 := fun _ => p

theorem last_iff (f : R.Token → S.Token) (p q : Prop) :
    Carries f b (last p) (last q) ↔ Transfer (b ∧ Injective f) p q :=
  ⟨fun h => h Fin.elim0, fun h _ => h⟩

def bind {A : Type} (e : A → R.Token) (T : A → Test R n) : Test R (n+1) :=
  fun v => ∃ x, e x = v 0 ∧ T x (Fin.tail v)

theorem bind_iff {A B : Type}
    {e : A → R.Token} {e' : B → S.Token}
    (f : R.Token → S.Token) (g : A → B)
    (inj : Injective e) (inj' : Injective e')
    (natural : ∀ x, e' (g x) = f (e x))
    (reflect : Injective f → ∀ a y, e' y = f a → ∃ x, e x = a)
    (T : A → Test R n) (U : B → Test S n) :
    Carries f b (bind e T) (bind e' U) ↔
      ∀ x, Carries f b (T x) (U (g x)) := by
  constructor
  · intro h x v
    have h0 := h (Fin.cons (e x) v)
    have hf : Fin.tail (f ∘ Fin.cons (e x) v) = f ∘ v := by
      funext i; simp [Fin.tail]
    simpa only [bind, Fin.cons_zero, Fin.tail_cons, hf, comp_apply, ← natural,
      inj.eq_iff, inj'.eq_iff, exists_eq_left] using h0
  · intro h v
    constructor
    · rintro ⟨x, e0, ht⟩
      exact ⟨g x, (natural x).trans (congrArg f e0), (h x _).go ht⟩
    · rintro hfb ⟨y, e0, hu⟩
      obtain ⟨x, ex⟩ := reflect hfb.2 _ _ e0
      obtain rfl : g x = y := inj' (by rw [natural, ex, e0]; rfl)
      exact ⟨x, ex, (h x _).back hfb hu⟩

def objects (s : Side) (T : s.cat R → Test R n) := bind (.obj s) T

variable (d : Raw)

@[simp] theorem objects_iff (s : Side) (T : s.cat d.R → Test d.R n) (U : s.cat d.S → Test d.S n) :
    Carries d.token b (objects s T) (objects s U) ↔
      ∀ X, Carries d.token b (T X) (U (d.obj s X)) := by
  apply bind_iff
  · intro _ _ h; cases h; rfl
  · intro _ _ h; cases h; rfl
  · exact fun _ => rfl
  · intro _ a _ h
    cases a <;> cases h
    exact ⟨_, rfl⟩

theorem Raw.obj_injective (hinj : Injective d.token) (s : Side) : Injective (d.obj s) := by
  intro X Y h
  have e : d.token (.obj s X) = d.token (.obj s Y) := by simp only [Raw.token, h]
  cases hinj e
  rfl


def arrows (s : Side) (X Y : s.cat R) (T : Mor X Y → Test R n) :=
  bind (.arr s) T

@[simp] theorem arrows_iff (s : Side) (X Y : s.cat d.R) (T) (U) :
    Carries d.token b (arrows s X Y T)
        (arrows s (d.obj s X) (d.obj s Y) U) ↔
      ∀ t, Carries (n := n) d.token b (T t) (U (d.arr s t)) := by
  apply bind_iff
  · intro _ _ h; cases h; rfl
  · intro _ _ h; cases h; rfl
  · exact fun _ => rfl
  · intro hinj a _ h
    cases a <;> try contradiction
    rw [Raw.token] at h
    cases (Token.arr.inj h).1
    obtain ⟨-, hX, hY, -⟩ := Token.arr.inj h
    cases d.obj_injective hinj _ (eq_of_heq hX)
    cases d.obj_injective hinj _ (eq_of_heq hY)
    exact ⟨_, rfl⟩

def muls (s : Side) (X Y Z : s.cat R) (T : IsoA (X ⊗ₒ Y) Z → Test R n) :=
  bind (.mul s) T

@[simp] theorem muls_iff (s : Side) (X Y Z : s.cat d.R) (T) (U) :
    Carries d.token b (muls s X Y Z T)
        (muls s (d.obj s X) (d.obj s Y) (d.obj s Z) U) ↔
      ∀ t, Carries (n := n) d.token b (T t) (U (d.mul s t)) := by
  apply bind_iff
  · intro _ _ h; cases h; rfl
  · intro _ _ h; cases h; rfl
  · exact fun _ => rfl
  · intro hinj a _ h
    cases a <;> try contradiction
    rw [Raw.token] at h
    cases (Token.mul.inj h).1
    obtain ⟨-, hX, hY, hZ, -⟩ := Token.mul.inj h
    cases d.obj_injective hinj _ (eq_of_heq hX)
    cases d.obj_injective hinj _ (eq_of_heq hY)
    cases d.obj_injective hinj _ (eq_of_heq hZ)
    exact ⟨_, rfl⟩

def units (s : Side) (X : s.cat R) (T : IsoA (tUnit (s.cat R)) X → Test R n) :=
  bind (.unit s) T

@[simp] theorem units_iff (s : Side) (X : s.cat d.R) (T) (U) :
    Carries d.token b (units s X T)
        (units s (d.obj s X) U) ↔
      ∀ t, Carries (n := n) d.token b (T t) (U (d.unit s t)) := by
  apply bind_iff
  · intro _ _ h; cases h; rfl
  · intro _ _ h; cases h; rfl
  · exact fun _ => rfl
  · intro hinj a _ h
    cases a <;> try contradiction
    rw [Raw.token] at h
    cases (Token.unit.inj h).1
    obtain ⟨-, hX, -⟩ := Token.unit.inj h
    cases d.obj_injective hinj _ (eq_of_heq hX)
    exact ⟨_, rfl⟩


def fibers (X : R.C) (P : R.G) (T : IsoA (R.η X) P → Test R n) :=
  bind .fiber T

@[simp] theorem fibers_iff (X : d.R.C) (P : d.R.G) (T) (U) :
    Carries d.token b (fibers X P T)
        (fibers (d.obj .c X) (d.obj .g P) U) ↔
      ∀ t, Carries (n := n) d.token b (T t) (U (d.fiber t)) := by
  apply bind_iff
  · intro _ _ h; cases h; rfl
  · intro _ _ h; cases h; rfl
  · exact fun _ => rfl
  · intro hinj a _ h
    cases a <;> try contradiction
    rw [Raw.token] at h
    obtain ⟨hx, hp, -⟩ := Token.fiber.inj h
    cases d.obj_injective hinj .c hx
    cases d.obj_injective hinj .g hp
    exact ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest
