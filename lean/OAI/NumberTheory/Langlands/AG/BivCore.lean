module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Field.Rat

/-!
# Bivariant operations

An abstract calculus shared among several papers. Bivariant operations will be
used both for intersection theory on ordinary schemes and on perfected spaces.
Here we lay out the minimal interface, independent of either realization.

* `CH X`: graded rational homology of a "good" space (in the main examples,
  Chow on quasi-projective schemes and on perfections thereof).
* `Op f` for `f : Y ⟶ X`: operations `CH T → CH U`, `T` a good test over
  `X`, `U` its pullback to `Y`. Compatible with proper push and commuting
  (in the sense of interchange). `X` and `Y` themselves need not be good,
  so this also works e.g. for large classifying spaces and ind/pro objects.
  In use assume `f` representable (`BRep`); we omit this condition in definitions.
* `Biv`: a choice of primitive operations. Validity for `Op` uses a double
  centralizer trick. This avoids needing any general commutativity theorem
  for bivariant Chow in positive characteristic.

We grade operations cohomologically.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

/-- Borel–Moore theory input to bivariant formalism. -/
class BM (C : Type 1) [Category.{1} C] where
  good : C → Prop
  bproper : ∀ {X Y : C}, (X ⟶ Y) → Prop
  /-- Graded rational homology (all degrees together). -/
  CH : C → Type 1
  [add : ∀ X, AddCommGroup (CH X)]
  [module' : ∀ X, Module ℚ (CH X)]
  /-- Pushforward; only specified for proper maps between good spaces. -/
  push : ∀ {X Y : C}, (X ⟶ Y) → CH X →ₗ[ℚ] CH Y
  /-- Part in homological degree `i`. -/
  grade : (X : C) → ℤ → Submodule ℚ (CH X)

attribute [instance_reducible, instance] BM.add BM.module'
export BM (CH push grade)

variable {C : Type 1} [Category.{1} C] [BM C] {X Y : C}

/-- Admissible as test space. -/
class Good (X : C) : Prop where
  out : BM.good X

/-- Proper morphism in the bivariant theory. -/
def BProper (f : X ⟶ Y) : Prop := BM.bproper f

/-- Representable: all pullbacks to good spaces are good. -/
def BRep (f : Y ⟶ X) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → Good U

variable (C) in
/-- Basic push and stability laws. -/
class BMLaws : Prop where
  rep_good {X Y : C} [Good X] [Good Y] (f : X ⟶ Y) : BRep f
  proper_rep {X Y : C} {f : X ⟶ Y} : BProper f → BRep f
  proper_iso {X Y : C} (f : X ⟶ Y) [IsIso f] : BProper f
  proper_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    BProper f → BProper g → BProper (f ≫ g)
  proper_base {X Y T U : C} {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} :
    BProper f → IsPullback v p f u → BProper p
  push_id {X : C} [Good X] (x : CH X) : push (𝟙 X) x = x
  push_comp {X Y Z : C} [Good X] [Good Y] [Good Z] {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : BProper f) (hg : BProper g) (x : CH X) :
    push (f ≫ g) x = push g (push f x)
  push_grade {X Y : C} [Good X] [Good Y] {f : X ⟶ Y}
      (hf : BProper f) {i : ℤ} {x : CH X} :
    x ∈ grade X i → push f x ∈ grade Y i

/-- A test square packed for indexing. -/
structure Test (f : Y ⟶ X) where
  T : C
  U : C
  good : Good T
  u : T ⟶ X
  v : U ⟶ Y
  p : U ⟶ T
  pb : IsPullback v p f u

/-- Unrestricted operation over `f`. -/
def Raw (f : Y ⟶ X) : Type 1 := (s : Test f) → CH s.T →ₗ[ℚ] CH s.U

namespace Raw

variable {f : Y ⟶ X}

instance : AddCommGroup (Raw f) :=
  inferInstanceAs (AddCommGroup ((s : Test f) → CH s.T →ₗ[ℚ] CH s.U))

instance : Module ℚ (Raw f) :=
  inferInstanceAs (Module ℚ ((s : Test f) → CH s.T →ₗ[ℚ] CH s.U))

/-- Operation evaluated in the cartesian square. -/
def act (α : Raw f) {T U : C} [ht : Good T] {u : T ⟶ X} {v : U ⟶ Y}
    {p : U ⟶ T} (s : IsPullback v p f u) : CH T →ₗ[ℚ] CH U := α ⟨T, U, ht, u, v, p, s⟩

/-- Compatibility with proper push. -/
def Natural (α : Raw f) : Prop :=
  ∀ ⦃T U T' U' : C⦄ [Good T] [Good T']
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    ⦃u' : T' ⟶ X⦄ ⦃v' : U' ⟶ Y⦄ ⦃p' : U' ⟶ T'⦄
    (s : IsPullback v p f u) (s' : IsPullback v' p' f u')
    ⦃a : T ⟶ T'⦄ ⦃b : U ⟶ U'⦄,
    BProper a → a ≫ u' = u → b ≫ v' = v → b ≫ p' = p ≫ a →
    ∀ x, α.act s' (push a x) = push b (α.act s x)

/-- Interchange law for the two operations applied in either order. -/
def Commutes {Z L : C} {g : L ⟶ Z} (α : Raw f) (β : Raw g) : Prop :=
  ∀ ⦃T U V W : C⦄ [Good T] [Good U] [Good V]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    ⦃u' : T ⟶ Z⦄ ⦃v' : V ⟶ L⦄ ⦃q : V ⟶ T⦄
    ⦃a : W ⟶ U⦄ ⦃b : W ⟶ V⦄
    (s : IsPullback v p f u) (t : IsPullback v' q g u')
    (h : IsPullback a b p q) (x : CH T),
    α.act (h.paste_horiz s) (β.act t x) = β.act (h.flip.paste_horiz t) (α.act s x)

lemma Commutes.symm {Z L : C} {g : L ⟶ Z} {α : Raw f} {β : Raw g}
    (h : α.Commutes β) : β.Commutes α := by
  intro T U V W _ _ _ u v p u' v' q a b s t l x
  exact (h t s l.flip x).symm

section

variable {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

lemma zero_act (s : IsPullback v p f u) (x : CH T) : (0 : Raw f).act s x = 0 := rfl

lemma add_act (α β : Raw f) (s : IsPullback v p f u) (x : CH T) :
    (α + β).act s x = α.act s x + β.act s x := rfl

lemma smul_act (r : ℚ) (α : Raw f) (s : IsPullback v p f u) (x : CH T) :
    (r • α).act s x = r • α.act s x := rfl

end
end Raw

variable (C) in
/-- Choice of primitive operations in a BM theory satisfying push axioms.
For actual use, choose primitives that are natural and pairwise commuting. -/
class Biv where
  laws : BMLaws C
  seed : ∀ {X Y : C} {f : Y ⟶ X}, Raw f → Prop

attribute [instance] Biv.laws

variable [Biv C]

namespace Raw

variable {f : Y ⟶ X}

/-- Commutes with every natural seed (over a representable map). -/
def Compatible (α : Raw f) : Prop :=
  ∀ ⦃Z L : C⦄ ⦃g : L ⟶ Z⦄ ⦃β : Raw g⦄,
    BRep g → β.Natural → Biv.seed β → α.Commutes β

/-- Natural and in the centralizer of both the natural seeds and the
natural operations compatible with those seeds. -/
structure Valid (α : Raw f) : Prop where
  natural : α.Natural
  central : ∀ ⦃Z L : C⦄ ⦃g : L ⟶ Z⦄ ⦃β : Raw g⦄,
    BRep g → β.Natural → Biv.seed β ∨ β.Compatible → α.Commutes β

lemma Valid.compatible {α : Raw f} (h : α.Valid) : α.Compatible :=
  fun _ _ _ _ r n s => h.central r n (.inl s)

lemma Valid.of_seed {α : Raw f} (hr : BRep f) (hn : α.Natural) (hs : Biv.seed α)
    (hc : α.Compatible) : α.Valid :=
  ⟨hn, fun _ _ _ _ r n h => h.elim (hc r n) (fun c => (c hr hn hs).symm)⟩

/-- Subspace of valid operations. -/
def valid (f : Y ⟶ X) : Submodule ℚ (Raw f) where
  carrier := {α | α.Valid}
  zero_mem' := by
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [zero_act, zero_act, map_zero]
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [zero_act, zero_act, map_zero]
  add_mem' := by
    rintro _ _ ⟨na, ca⟩ ⟨nb, cb⟩
    constructor
    · intro T U T' U' _ _ u v p u' v' p' s s' a b r eu ev ep x
      rw [add_act, add_act, na s s' r eu ev ep, nb s s' r eu ev ep, map_add]
    · intro _ _ _ _ r n c T U V W _ _ _ u v p u' v' q a b s t h x
      rw [add_act, add_act, ca r n c s t h, cb r n c s t h, map_add]
  smul_mem' := by
    rintro _ _ ⟨na, ca⟩
    constructor
    · intro T U T' U' _ _ u v p u' v' p' s s' a b r eu ev ep x
      rw [smul_act, smul_act, na s s' r eu ev ep, map_smul]
    · intro _ _ _ _ r n c T U V W _ _ _ u v p u' v' q a b s t h x
      rw [smul_act, smul_act, ca r n c s t h, map_smul]

end Raw

/- Use an opaque copy for performance (prevent expansion of
subtype/Pi instances in consumer code). -/
structure OpModel (f : Y ⟶ X) where
  carrier : Type 1
  [add : AddCommGroup carrier]
  [mod' : Module ℚ carrier]
  equiv : carrier ≃ₗ[ℚ] ↥(Raw.valid f)

opaque opModel (f : Y ⟶ X) : OpModel f :=
  { carrier := ↥(Raw.valid f)
    equiv := LinearEquiv.refl _ _ }

/-- Bivariant operations: an opaque copy of `↥(Raw.valid f)`. -/
def Op (f : Y ⟶ X) : Type 1 := (opModel f).carrier

namespace Op

variable {f : Y ⟶ X}

instance : AddCommGroup (Op f) := (opModel f).add
instance : Module ℚ (Op f) := (opModel f).mod'

/-- Identify operations with valid raw operations. -/
def equivValid : Op f ≃ₗ[ℚ] ↥(Raw.valid f) := (opModel f).equiv

/-- Underlying raw operation. -/
def raw (α : Op f) : Raw f := (equivValid α).1

/-- Package a valid raw operation. -/
def mk (α : Raw f) (h : α.Valid) : Op f := equivValid.symm ⟨α, h⟩

@[simp] lemma raw_mk (α : Raw f) (h : α.Valid) : (mk α h).raw = α :=
  congrArg Subtype.val ((equivValid (f := f)).apply_symm_apply ⟨α, h⟩)

/-- The action in the cartesian square. -/
def act (α : Op f) {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) : CH T →ₗ[ℚ] CH U := α.raw.act s

lemma valid (α : Op f) : α.raw.Valid := (equivValid α).2

@[ext]
lemma ext {α β : Op f}
    (h : ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u) (x : CH T), α.act s x = β.act s x) : α = β := by
  apply equivValid.injective
  apply Subtype.ext
  funext s
  have := s.good
  exact LinearMap.ext (h _ _ _ _ _ s.pb)

/-- Naturality for proper push. -/
lemma natural (α : Op f) {T U T' U' : C} [Good T] [Good T']
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    {u' : T' ⟶ X} {v' : U' ⟶ Y} {p' : U' ⟶ T'}
    (s : IsPullback v p f u) (s' : IsPullback v' p' f u')
    {a : T ⟶ T'} {b : U ⟶ U'}
    (ha : BProper a) (eu : a ≫ u' = u) (ev : b ≫ v' = v) (ep : b ≫ p' = p ≫ a)
    (x : CH T) :
    α.act s' (push a x) = push b (α.act s x) :=
  α.valid.natural s s' ha eu ev ep x

/-- Interchange law. -/
lemma comm {Z L : C} {g : L ⟶ Z} (α : Op f) (β : Op g) (hg : BRep g)
    {T U V W : C} [Good T] [Good U] [Good V]
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    {u' : T ⟶ Z} {v' : V ⟶ L} {q : V ⟶ T}
    {a : W ⟶ U} {b : W ⟶ V}
    (s : IsPullback v p f u) (t : IsPullback v' q g u')
    (h : IsPullback a b p q) (x : CH T) :
    α.act (h.paste_horiz s) (β.act t x) = β.act (h.flip.paste_horiz t) (α.act s x) :=
  α.valid.central hg β.valid.natural (.inr β.valid.compatible) s t h x

/-- Homogeneity of cohomological degree `i`. -/
def HasDegree (α : Op f) (i : ℤ) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u) ⦃j : ℤ⦄ ⦃x : CH T⦄,
    x ∈ grade T j → α.act s x ∈ grade U (j - i)

end Op
end OAI.NumberTheory.Langlands.AG
