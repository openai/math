module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.CategoryTheory.Category.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSDSpec.Skylark.Patterns

inductive Code where
  | one
  | bit
  | pair (a b : Code)
  | fin (n : ℕ)

namespace Code

@[instance_reducible]
def Ty : Code → Type :=
  Code.rec Unit Bool (fun _ _ A B => A × B) (fun n => Fin (n+1))

instance (a : Code) : Nonempty a.Ty := by
  induction a with
  | one => exact ⟨()⟩
  | bit => exact ⟨false⟩
  | pair a b ha hb => exact ⟨(ha.some, hb.some)⟩
  | fin n => exact (inferInstance : Nonempty (Fin (n+1)))

instance (a : Code) : Finite a.Ty := by
  induction a with
  | one => exact (inferInstance : Finite Unit)
  | bit => exact (inferInstance : Finite Bool)
  | pair a b ha hb => exact (inferInstance : Finite (a.Ty × b.Ty))
  | fin n => exact (inferInstance : Finite (Fin (n+1)))

end Code

inductive Stage where
  | full
  | reader

/-- A constraint requiring a function of the letter to be available
through a sensor (or quiet). -/
structure Test (S : Type) (a : Code) where
  reader : S
  out : Code
  f : a.Ty → out.Ty

structure Pattern (S : Type) (stage : Stage := .full) where
  code : Code
  tests : List (Test S code)
  sep : ∀ x y : code.Ty, (∀ t ∈ tests, t.f x = t.f y) → x = y

variable {S : Type} {m : Stage}

def Test.comp {a b : Code} (f : a.Ty → b.Ty) (t : Test S b) : Test S a :=
  ⟨t.reader,t.out,t.f ∘ f⟩

namespace Pattern

abbrev Letter (U : Pattern S m) := U.code.Ty

variable (S) in
@[instance_reducible]
def term : Pattern S m := ⟨.one, [], fun _ _ _ => rfl⟩

@[instance_reducible]
def prod (U V : Pattern S m) : Pattern S m where
  code := .pair U.code V.code
  tests := U.tests.map (Test.comp Prod.fst) ++ V.tests.map (Test.comp Prod.snd)
  sep := by
    intro x y h
    exact Prod.ext
      (U.sep _ _ fun t ht => h (t.comp Prod.fst)
        (List.mem_append_left _ (List.mem_map_of_mem ht)))
      (V.sep _ _ fun t ht => h (t.comp Prod.snd)
        (List.mem_append_right _ (List.mem_map_of_mem ht)))

@[instance_reducible]
def single (a : Code) (s : S) : Pattern S m :=
  ⟨a, [⟨s,a,id⟩], fun _ _ h => h _ List.mem_cons_self⟩

def support (U : Pattern S m) : Set S := Test.reader '' {t | t ∈ U.tests}

end Pattern

variable [SemilatticeInf S]

@[instance_reducible]
def Test.rename {a : Code} (e : S ≃o S) (t : Test S a) : Test S a :=
  ⟨e t.reader, t.out, t.f⟩

namespace Pattern

@[instance_reducible]
def rename (e : S ≃o S) (U : Pattern S m) : Pattern S m :=
  ⟨U.code,U.tests.map (Test.rename e), fun _ _ h =>
    U.sep _ _ (fun t ht => h (t.rename e) (List.mem_map_of_mem ht))⟩

/-- Entailment. `joint` says anything determined by a finite joint
observation is available; this includes constants via the empty family. -/
inductive Entails (U : Pattern S m) :
    S → (a : Code) → (U.Letter → a.Ty) → Prop where
  | test {t} : t ∈ U.tests → Entails U t.reader t.out t.f
  | joint {s a f} (I : Type) [Finite I] (b : I → Code) (g : ∀ i, U.Letter → (b i).Ty) :
      (∀ i, Entails U s (b i) (g i)) →
      (∀ x y, (∀ i, g i x = g i y) → f x = f y) →
      Entails U s a f
  | mono {s t a f} : Entails U s a f → s ≤ t → Entails U t a f
  | inf {s t a f} : m = .full →
      Entails U s a f → Entails U t a f → Entails U (s ⊓ t) a f

def agree (U : Pattern S m) (s : S) (x y : U.Letter) : Prop :=
  ∀ ⦃a f⦄, U.Entails s a f → f x = f y

variable {U V : Pattern S m}

structure Arrow (U V : Pattern S m) where
  toFun : U.Letter → V.Letter
  respects (s : S) ⦃x y⦄ : U.agree s x y → V.agree s (toFun x) (toFun y)

instance : SmallCategory (Pattern S m) where
  Hom := Arrow
  id _ := ⟨id,fun _ _ _ h => h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ _ _ h => g.respects _ (f.respects _ h)⟩

instance : CoeFun (U ⟶ V) (fun _ => U.Letter → V.Letter) := ⟨Arrow.toFun⟩

variable [OrderBot S]

def silent (a : U ⟶ V) : Prop :=
  ∀ ⦃x y⦄, U.agree ⊥ x y → a x = a y

@[instance_reducible]
def fiber (a : U ⟶ V) : Pattern S m :=
  ⟨U.code, ⟨⊥, V.code, a⟩ :: U.tests,
    fun _ _ h => U.sep _ _ fun _ ht => h _ (List.mem_cons_of_mem _ ht)⟩

end Pattern

variable [OrderBot S]

/-- Normalized dimension law on patterns. Upper bound through any
whole-letter sensor automatic: there is an injective arrow to
`single` with quiet fiber. Likewise dimensions are iso-invariant. -/
structure Law (v : S → ℝ) (d : Pattern S → ℝ) : Prop where
  nonneg (U) : 0 ≤ d U
  quiet {U} : Pattern.silent (𝟙 U) → d U = 0
  prod (U V) : d (U.prod V) = d U + d V
  fiber {U V} (a : U ⟶ V) : d U ≤ d V + d (Pattern.fiber a)
  single (a s) : d (Pattern.single a s) = v s * Real.log (Nat.card a.Ty)

end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
