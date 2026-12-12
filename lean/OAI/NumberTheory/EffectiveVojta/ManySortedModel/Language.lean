module

public import Mathlib.Data.Finset.Image
public import Mathlib.Basic.Denumerable

/-!
# Many-sorted structures for first-order transfer

`ManySortedModel C` interprets each type family `A : Fam C` as a sort and each
tagged section over the contexts in `C` as a function symbol. The sort
`A ⟶ₛ B` represents functions.

Numeric codes identify sorts by tag and symbols by the pair of sort and symbol
tags. `tag%` hashes a string, and `Tag.join` combines tags. A dictionary proof
checks consistent interpretation on the finite support of the theory and query,
so no global injectivity property of the hash function is required.
-/

@[expose] public section
namespace OAI.NumberTheory.EffectiveVojta

universe u v

inductive Tag
  | atom (n : ℕ)
  | join (a b : Tag)

namespace Tag

-- Just to get low collision rates for our use; of course no correctness
-- depends on injectivity. Prefer operations that reduce quickly in the kernel.
def modulus : ℕ := 2^89-1

def block (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.casesOn n f (fun _ => f)

def combine (x y : ℕ) : ℕ :=
  block x (block y (fun x y => (((x+y+179147)*(x+y+179147)+x)%modulus))) x y

def key : Tag → ℕ
  | atom n => n
  | join a b => combine a.key b.key

/-- A tag derived from literal text. -/
macro:max "tag% " s:str : term => do
  -- syntax convenience: digest the text here and generate a natural literal
  let n := s.getString.toUTF8.data.foldl
    (fun n c => (n * 1000003 + c.toNat) % (2^89 - 1)) 1
  `(Tag.atom $(Lean.quote n))

end Tag

/-- A sort. -/
structure Fam (C : Type u) where
  tag : Tag
  ty : C → Type
  nonempty : ∀ c, Nonempty (ty c)

namespace Fam
variable {C : Type u}

instance : CoeFun (Fam C) (fun _ => C → Type) := ⟨ty⟩

def key (A : Fam C) : ℕ := A.tag.key

def prop : Fam C := ⟨tag% "Fam.prop", fun _ => Prop, fun _ => ⟨True⟩⟩

def arr (A B : Fam C) : Fam C :=
  ⟨.join (tag% "Fam.arr") (.join A.tag B.tag),
    fun c => A c → B c, fun c => (B.nonempty c).map (fun b _ => b)⟩

end Fam

scoped infixr:25 " ⟶ₛ " => Fam.arr

/-- A structure interpreting each sort `A` and each (tagged) section. Also
has application at each pair of sorts, and a unary relation for "is true".
There are *no* axioms. See `Event` for transfer. -/
structure ManySortedModel (C : Type u) where
  ty : Fam C → Type
  fn (A : Fam C) (t : Tag) : (∀ c, A c) → ty A
  app : {A B : Fam C} → ty (A ⟶ₛ B) → ty A → ty B
  truth : ty .prop → Prop

namespace ManySortedModel

variable {C : Type u} {A B : Fam C}

instance (M : ManySortedModel C) : CoeFun (M.ty (A ⟶ₛ B)) (fun _ => M.ty A → M.ty B) :=
  ⟨M.app⟩
instance (M : ManySortedModel C) : CoeSort (M.ty .prop) Prop := ⟨M.truth⟩

/-- The standard structures. -/
def std (c : C) : ManySortedModel C where
  ty X := X c
  fn _ _ f := f c
  app g x := g x
  truth p := p

def env (M : ManySortedModel C) : List (Fam C) → Type
  | [] => Unit
  | X :: Δ => M.ty X × M.env Δ

/-- Property expressible by applying an internal predicate. -/
def Internal (M : ManySortedModel C) (p : M.ty A → Prop) : Prop :=
  ∃ q : M.ty (A ⟶ₛ .prop), ∀ x, (q x) ↔ p x

/-- Countable saturation, only for `Internal` predicates. -/
class Saturated (M : ManySortedModel C) : Prop where
  prefixes : ∀ {A : Fam C} (q : ℕ → M.ty (A ⟶ₛ .prop)),
    (∀ n : ℕ, ∃ x, ∀ i < n, q i x) → ∃ x, ∀ i, q i x

theorem saturate (M : ManySortedModel C) [M.Saturated] {ι : Type v} [Countable ι]
    (p : ι → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, p i x) :
    ∃ x, ∀ i, p i x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h0 =>
    obtain ⟨x, _⟩ := h ∅
    exact ⟨x, fun i => isEmptyElim i⟩
  | inr h1 =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let q := fun i => (hp (f i)).choose
    have eqn (i x) : (q i x) ↔ p (f i) x := (hp (f i)).choose_spec x
    have hfin (n : ℕ) : ∃ x, ∀ i < n, q i x := by
      obtain ⟨x, hx⟩ := h ((Finset.range n).image f)
      exact ⟨x, fun i hi => (eqn i x).2
        (hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))⟩
    obtain ⟨x, hx⟩ := Saturated.prefixes q hfin
    refine ⟨x, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := hf i
    exact (eqn j x).1 (hx j)

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
