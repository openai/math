module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Data
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Properties of the analytic recurrence (fixed parameters)

`Ready F`: each `F.obj` satisfies the strict recurrence estimates;
also after masking by a projector from the complex span of
coefficient operators. Operators are static and zero-delay.
Designated sequences go to split exact sequences on each lane.

Applies to short and long windows alike. No uniformity in the
horizon here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort

open CategoryTheory Limits BSD.Depth BSD.P3.Vol BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]
variable {S : Set Nat.Primes}

/-- Exactness on designated sequences on each lane. -/
def Splits (F : Entries S ⥤ Pair C ℤ) : Prop :=
  ∀ T : ShortComplex (Entries S), Coeff.Designated T.f.hom.hom T.g.hom.hom →
    ∀ n, ∃ h : ((F.map T.f).f n ≫ (F.map T.g).f n) = 0,
      Nonempty (ShortComplex.mk _ _ h).Splitting

lemma Splits.splitting {F : Entries S ⥤ Pair C ℤ} [F.Additive]
    (hf : Splits F) (T : ShortComplex (Entries S)) (h : Coeff.Designated T.f.hom.hom T.g.hom.hom)
    (n : ℤ) : Nonempty (((T.map F).map (Pair.eval _ n)).Splitting) :=
  let ⟨_,s⟩ := hf T h n
  s

/-- Operator algebra attached to an entry. -/
def operators [Linear ℂ C] (F : Entries S ⥤ C) (X : Entries S) :
    Submodule ℂ (F.obj X ⟶ F.obj X) :=
  Submodule.span ℂ (Set.range (fun f : X ⟶ X => F.map f))

lemma map_mem [Linear ℂ C] (F : Entries S ⥤ C) {X : Entries S} (f : X ⟶ X) :
    F.map f ∈ operators F X :=
  Submodule.subset_span ⟨_,rfl⟩

lemma id_mem [Linear ℂ C] (F : Entries S ⥤ C) (X : Entries S) :
    𝟙 (F.obj X) ∈ operators F X := by simpa using map_mem F (𝟙 X)

variable {P : Probe} [P.Saturated]

structure Ready (F : Entries S ⥤ Pair (EntCat (Ban ℂ P)) ℤ) : Prop where
  zero (X : Entries S) (n : ℤ) (h : n ≤ 0) : IsZero ((F.obj X).R n)
  splits : Splits F
  strict (X : Entries S) : Fold.Strict Ban.rank (F.obj X)
  strict_mask {X} {b : F.obj X ⟶ F.obj X} (h : b ∈ operators F X) (sq : b ≫ b = b) :
    Fold.Strict Ban.rank ((F.obj X).mask b sq)
  pinned {X} {b : F.obj X ⟶ F.obj X} (h : b ∈ operators F X) (n : ℤ) :
    P5.Windows.Pinned (b.f n)

end BSD.P4.OpenPort

/-!
# Comparison of two systems in a realization

An additive realization may not be complex-linear. Accordingly,
include scalar actions when stating a natural comparison.
-/


namespace BSD.P4.OpenPort

open CategoryTheory BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]
variable {D : Type*} [Category* D] [Abelian D]

abbrev coho (H : C ⥤ D) [H.Additive] (n : ℤ) : Pair C ℤ ⥤ D :=
  Pair.mapFunctor ℤ H ⋙ Pair.complexFunctor D ℤ ⋙
    HomologicalComplex.homologyFunctor D _ n

universe u v

variable {A : Type*} [Category* A]
variable {E : Type u} [Category.{v} E]

variable [Linear ℂ C]

structure View (H : C ⥤ E) (F G : A ⥤ C) where
  atObj (X : A) : H.obj (F.obj X) ≅ H.obj (G.obj X)
  natural {X Y} (z : ℂ) (f : X ⟶ Y) :
    H.map (z • F.map f) ≫ (atObj Y).hom =
      (atObj X).hom ≫ H.map (z • G.map f)

end BSD.P4.OpenPort

end OAI.NumberTheory.BirchSwinnertonDyer
