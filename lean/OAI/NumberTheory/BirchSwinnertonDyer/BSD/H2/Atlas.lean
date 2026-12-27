module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Predicate atlas

Lightweight interface independent of full arithmetic/entropy machinery.
Indexed by an arbitrary preadditive category `L`; precompose by an additive
functor if desired.

For each label:
* object in the generic predicate category; its subobject lattice has
  a nonnegative lsc height vanishing on zero, whole predicates;
* objects in local predicate categories for measured places and a window [0,t];
* order-compatible reduction (“specialization”) maps on subobjects, scaling length;
* determinant excess inequality.

The concrete instance in this project comes from the entropy-emitter calculus.
In `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Bouquet.atlas`, the excess inequality
follows by applying the grade inequality to a sheared pair of indicators.
-/

@[expose] public noncomputable section
universe w v u k

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat
open scoped ENNReal

/-- Ambient length category together with a representation of labels. -/
structure Cabinet (L : Type u) [Category.{v} L] [Preadditive L] where
  C : Type w
  [cat : SmallCategory C]
  [ab : Abelian C]
  [length : Length C]
  [complete : Length.Complete C]
  inc : L ⥤ C
  [additive : inc.Additive]

variable {L : Type u} [Category.{v} L] [Preadditive L]
variable {L' : Type*} [Category* L'] [Preadditive L']

namespace Cabinet
attribute [instance] cat ab length complete additive

abbrev Cut (c : Cabinet L) (A : L) := Subobject (c.inc.obj A)

abbrev push (c : Cabinet L) {A B : L} (f : A ⟶ B) (x : c.Cut A) : c.Cut B :=
  x.push (c.inc.map f)

abbrev pull (c : Cabinet L) {A B : L} (f : A ⟶ B) (y : c.Cut B) : c.Cut A :=
  y.pull (c.inc.map f)

def precomp (c : Cabinet L) (F : L' ⥤ L) [F.Additive] : Cabinet L' where
  C := c.C
  inc := F ⋙ c.inc

end Cabinet

/-- Cut categories, heights and reductions. Local windows [0,t]; content only
for nonnegative t. -/
structure Atlas (L : Type u) [Category.{v} L] [Preadditive L]
    {V : Type k} (wt : V → ℝ) where
  gen : Cabinet.{w} L
  loc : V → ℝ → Cabinet.{w} L
  ht {A : L} : gen.Cut A → ℝ≥0∞
  red (v : V) (t : ℝ) {A : L} : gen.Cut A → (loc v t).Cut A
  ht_lsc (A : L) : LowerSemicontinuous (ht (A := A))
  ht_top (A : L) : ht (⊤ : gen.Cut A) = 0
  ht_bot (A : L) : ht (⊥ : gen.Cut A) = 0
  red_top (v : V) {t : ℝ} (h : 0 ≤ t) (A : L) :
    red v t (⊤ : gen.Cut A) = ⊤
  size_red (v : V) {t : ℝ} (h : 0 ≤ t) {A : L} (x : gen.Cut A) :
    size (red v t x) = t * size x
  red_pull (v : V) {t : ℝ} (h : 0 ≤ t) {A B : L} (f : A ⟶ B)
      {x : gen.Cut A} {y : gen.Cut B} :
    x ≤ gen.pull f y → red v t x ≤ (loc v t).pull f (red v t y)
  wt_nonneg (v) : 0 ≤ wt v
  excess {A B : L} (f : A ⟶ B) (x : gen.Cut A) (y : gen.Cut B)
      (S : Finset V) (t : V → ℝ) (h : ∀ v, 0 ≤ t v) :
    ht (x ⊓ gen.pull f y) + ht (gen.push f x ⊔ y) +
      ∑ v ∈ S, ENNReal.ofReal (wt v *
        (size (red v (t v) x ⊓ (loc v (t v)).pull f (red v (t v) y)) -
          t v * size (x ⊓ gen.pull f y))) ≤ ht x + ht y

namespace Atlas
variable {V : Type k} {wt : V → ℝ} (M : Atlas L wt)

/-- Change the label category. -/
def precomp (F : L' ⥤ L) [F.Additive] : Atlas L' wt where
  gen := M.gen.precomp F
  loc v t := (M.loc v t).precomp F
  ht := M.ht
  red v t := M.red v t
  ht_lsc A := M.ht_lsc (F.obj A)
  ht_top A := M.ht_top (F.obj A)
  ht_bot A := M.ht_bot (F.obj A)
  red_top v _ h A := M.red_top v h (F.obj A)
  size_red v _ h _ x := M.size_red v h x
  red_pull v _ h _ _ f := M.red_pull v h (F.map f)
  wt_nonneg := M.wt_nonneg
  excess f := M.excess (F.map f)

end Atlas
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
