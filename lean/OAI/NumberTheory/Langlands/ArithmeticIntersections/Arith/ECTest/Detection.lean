module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.Bind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import Mathlib.Order.Filter.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Fin.VecNotation

/-!
# The detection filter

Valid tests are those preserved by every strong map, and reflected by
every strong map injective on tokens. We want a continuum-sized family of
valid tests so that any function on tokens preserving them is a strong map.
Rather than explicitly stitching together a family, work with the resulting
filter. Eventually token maps have property P if there are ≤ continuum many
valid tests such that every function preserving them has property P.
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest

open Token
open scoped Ac

open Filter Cardinal

structure Candidate where
  R : Arith
  S : Arith
  f : R.Token → S.Token

@[instance_reducible] def Raw.candidate (d : Raw) : Candidate :=
  ⟨d.R, d.S, d.token⟩

/-- Valid test in the given arity. -/
structure Valid where
  n : ℕ
  T : ∀ R, Test R n
  ok : ∀ {R S} (m : Map R S), m.Strong →
    Carries (raw m).token True (T R) (T S)

def Valid.Pass (v : Valid) (c : Candidate) : Prop :=
  Carries c.f False (v.T c.R) (v.T c.S)

section

variable {Ω : Type 1} (g : Ω → Candidate)

def Enforced (P : Ω → Prop) : Prop :=
  ∃ (I : Type) (V : I → Valid), #I ≤ 𝔠 ∧ ∀ x, (∀ i, (V i).Pass (g x)) → P x

theorem enforce_all {ι : Type} (h : #ι ≤ 𝔠)
    {P : ι → Ω → Prop} (hp : ∀ i, Enforced g (P i)) :
    Enforced g (fun x => ∀ i, P i x) := by
  choose I V hI e using hp
  refine ⟨(i : ι) × I i, fun ij => V ij.1 ij.2, ?_, fun x hx i => e i _ fun j => hx ⟨i, j⟩⟩
  rw [mk_sigma]
  refine (sum_le_sum _ _ hI).trans ?_
  rw [sum_const, lift_id, lift_id]
  exact mul_le_of_le aleph0_lt_continuum.le h le_rfl

def detecting : Filter Ω where
  sets := {P | Enforced g P}
  univ_sets := ⟨Empty, Empty.elim, by simp, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨I, V, hI, e⟩ h
    exact ⟨I, V, hI, fun x hx => h (e x hx)⟩
  inter_sets := by
    rintro _ _ ⟨I, V, hI, e⟩ ⟨J, W, hJ, f⟩
    refine ⟨I ⊕ J, Sum.elim V W, ?_, fun x hx =>
      ⟨e x fun i => hx (.inl i), f x fun j => hx (.inr j)⟩⟩
    rw [mk_sum, lift_id, lift_id]
    exact add_le_of_le aleph0_lt_continuum.le hI hJ

variable {g}

theorem combine {ι : Type} (h : #ι ≤ 𝔠) {P : Ω → ι → Prop}
    (hp : ∀ i, ∀ᶠ x in detecting g, P x i) :
    ∀ᶠ x in detecting g, ∀ i, P x i :=
  enforce_all g h (P := fun i x => P x i) hp

theorem combineSide {P : Ω → Side → Prop}
    (hp : ∀ s, ∀ᶠ x in detecting g, P x s) :
    ∀ᶠ x in detecting g, ∀ s, P x s :=
  ((hp .c).and (hp .g)).mono (by rintro x ⟨_, _⟩ (_|_) <;> assumption)

end

abbrev probing := detecting Raw.candidate

/-- Probe a property of token maps by one test. -/
theorem probeAt {Ω : Type 1} {g : Ω → Candidate} {P : Ω → Prop}
    {n : ℕ} (T : ∀ R, Test R n)
    (h : (∀ {R S} (m : Map R S), m.Strong → Carries (raw m).token True (T R) (T S)) ∧
      (∀ x, Carries (g x).f False (T _) (T _) → P x)) :
    ∀ᶠ x in detecting g, P x :=
  ⟨Unit, fun _ => ⟨_, T, h.1⟩, le_trans (by simp) aleph0_lt_continuum.le, fun x hx => h.2 x (hx ())⟩

/-- Probe a property of typed token maps by one test. -/
theorem probe {P : Raw → Prop} {n : ℕ} (T : ∀ R, Test R n)
    (h : (∀ {R S} (m : Map R S), m.Strong → Carries (raw m).token True (T R) (T S)) ∧
      (∀ d : Raw, Carries d.token False (T _) (T _) → P d)) :
    ∀ᶠ d in probing, P d :=
  probeAt T h

/-! ## Reduction to typed maps -/

abbrev rough := detecting (id : Candidate → _)

@[instance_reducible] def Candidate.ObjData (c : Candidate) : Type :=
  {d : (s : Side) → s.cat c.R → s.cat c.S //
    ∀ s X, Token.obj s (d s X) = c.f (.obj s X)}

theorem typedObj : ∀ᶠ c in rough, Nonempty c.ObjData := by
  have h : ∀ᶠ c in rough, ∀ s (X : Side.cat s c.R), ∃ Y, Token.obj s Y = c.f (.obj s X) := by
    apply combineSide; intro s
    apply probeAt (fun _ => objects s fun _ => last True)
    constructor
    · simp only [objects_iff, last_iff]
      exact fun _ _ _ => of_iff Iff.rfl
    · intro c h X
      obtain ⟨Y, hY, -⟩ := (h (fun _ => .obj s X)).go ⟨X, rfl, trivial⟩
      exact ⟨Y, hY⟩
  exact h.mono fun _ hc =>
    ⟨⟨fun s X => (hc s X).choose, fun s X => (hc s X).choose_spec⟩⟩

private theorem obj_eq {c : Candidate} (d : c.ObjData) {s : Side} {X Y}
    (h : Token.obj s Y = c.f (.obj s X)) : Y = d.val s X := by
  rw [← d.property] at h
  cases h; rfl

theorem typedArr : ∀ᶠ c in rough, ∀ s (d : c.ObjData) (X Y) (f : Mor X Y),
    ∃ g : Mor (d.val s X) (d.val s Y), Token.arr s g = c.f (.arr s f) := by
  apply combineSide; intro s
  apply probeAt (fun _ => objects s fun X => objects s fun Y =>
    arrows s X Y fun _ => last True)
  constructor
  · simp only [objects_iff, arrows_iff, last_iff]
    exact fun _ _ _ _ _ => of_iff Iff.rfl
  · intro c h d X Y f
    obtain ⟨_, hx, _, hy, g, hg, -⟩ := (h ![.obj s X, .obj s Y, .arr s f]).go
      ⟨X, rfl, Y, rfl, f, rfl, trivial⟩
    cases obj_eq d (X := X) hx
    cases obj_eq d (X := Y) hy
    exact ⟨g, hg⟩

theorem typedMul : ∀ᶠ c in rough, ∀ s (d : c.ObjData) (X Y Z) (i : IsoA (X ⊗ₒ Y) Z),
    ∃ j : IsoA (d.val s X ⊗ₒ d.val s Y) (d.val s Z), Token.mul s j = c.f (.mul s i) := by
  apply combineSide; intro s
  apply probeAt (fun _ => objects s fun X => objects s fun Y => objects s fun Z =>
    muls s X Y Z fun _ => last True)
  constructor
  · simp only [objects_iff, muls_iff, last_iff]
    exact fun _ _ _ _ _ _ => of_iff Iff.rfl
  · intro c h d X Y Z i
    obtain ⟨_, hx, _, hy, _, hz, j, hj, -⟩ :=
      (h ![.obj s X, .obj s Y, .obj s Z, .mul s i]).go
      ⟨X, rfl, Y, rfl, Z, rfl, i, rfl, trivial⟩
    cases obj_eq d (X := X) hx
    cases obj_eq d (X := Y) hy
    cases obj_eq d (X := Z) hz
    exact ⟨j, hj⟩

theorem typedUnit : ∀ᶠ c in rough, ∀ s (d : c.ObjData) (X) (i : IsoA (tUnit _) X),
    ∃ j : IsoA (tUnit _) (d.val s X), Token.unit s j = c.f (.unit s i) := by
  apply combineSide; intro s
  apply probeAt (fun _ => objects s fun X => units s X fun _ => last True)
  constructor
  · simp only [objects_iff, units_iff, last_iff]
    exact fun _ _ _ _ => of_iff Iff.rfl
  · intro c h d X i
    obtain ⟨_, hx, j, hj, -⟩ := (h ![.obj s X, .unit s i]).go ⟨X, rfl, i, rfl, trivial⟩
    cases obj_eq d (X := X) hx
    exact ⟨j, hj⟩

theorem typedFiber : ∀ᶠ c in rough, ∀ (d : c.ObjData) (X P) (i : IsoA (c.R.η X) P),
    ∃ j : IsoA (c.S.η (d.val .c X)) (d.val .g P), Token.fiber j = c.f (.fiber i) := by
  apply probeAt (fun _ => objects .c fun X => objects .g fun P =>
    fibers X P fun _ => last True)
  constructor
  · simp only [objects_iff, fibers_iff, last_iff]
    exact fun _ _ _ _ _ => of_iff Iff.rfl
  · intro c h d X P i
    obtain ⟨_, hx, _, hp, j, hj, -⟩ := (h ![.obj .c X, .obj .g P, .fiber i]).go
      ⟨X, rfl, P, rfl, i, rfl, trivial⟩
    cases obj_eq d (s := .c) (X := X) hx
    cases obj_eq d (s := .g) (X := P) hp
    exact ⟨j, hj⟩

theorem typed : ∀ᶠ c in rough, ∃ d : Raw, d.candidate = c := by
  filter_upwards [typedObj, typedArr, typedMul, typedUnit, typedFiber]
    with c ⟨o⟩ harr hmul hunit hfiber
  let d : Raw :=
    { R := c.R
      S := c.S
      obj := o.val
      arr := fun s {x y} f => (harr s o x y f).choose
      mul := fun s {x y z} i => (hmul s o x y z i).choose
      unit := fun s {x} i => (hunit s o x i).choose
      fiber := fun {x y} i => (hfiber o x y i).choose }
  have eq : d.token = c.f := by
    funext t
    cases t
    · exact o.property ..
    · exact (harr _ o _ _ _).choose_spec
    · exact (hmul _ o _ _ _ _).choose_spec
    · exact (hunit _ o _ _).choose_spec
    · exact (hfiber o _ _ _).choose_spec
  exact ⟨d, congrArg (Candidate.mk c.R c.S) eq⟩

/-- Any eventual property of typed maps yields the same eventual property
of candidate token maps. -/
theorem of_typed {P : Candidate → Prop} (h : ∀ᶠ d in probing, P d.candidate) :
    ∀ᶠ c in rough, P c := by
  obtain ⟨I, V, sz, e⟩ := h
  have h' : ∀ᶠ c in rough, ∀ i, (V i).Pass c := ⟨I, V, sz, fun _ => id⟩
  filter_upwards [typed, h']
  rintro _ ⟨d, rfl⟩
  exact e d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest
