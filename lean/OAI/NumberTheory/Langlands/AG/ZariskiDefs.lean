module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

/-!
# Zariski locality and sheaf condition: definitions
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
variable {X Y : Space k}

open Space

/-- A property of affine points holds on a neighborhood of the prime `p`. -/
def Near (p : PrimeSpectrum A) (P : ∀ {B}, (A ⟶ B) → Prop) : Prop :=
  ∃ s ∉ p.asIdeal, ∀ ⦃B⦄ (φ : A ⟶ B), IsUnit (φ s) → P φ

/-- A property of affine points holds locally everywhere. -/
def ZLocal (A : CommAlgCat.{0} k) (P : ∀ {B}, (A ⟶ B) → Prop) : Prop :=
  ∀ p, Near p P

/-- The point `x` is locally in the subspace S. -/
def Subsp.LocalMem (S : Subsp X) (x : X A) : Prop :=
  ZLocal A fun φ => S.mem (X.map φ x)

/-- All points are locally in S. -/
def Subsp.Covering (S : Subsp X) : Prop :=
  ∀ ⦃A⦄ (x : X A), S.LocalMem x

/-- S is closed under gluing. -/
def Subsp.Saturated (S : Subsp X) : Prop :=
  ∀ ⦃A⦄ ⦃x : X A⦄, S.LocalMem x → S.mem x

/-- The points x and y are locally equal. -/
def LocEq (x y : X A) : Prop :=
  ZLocal A fun φ => X.map φ x = X.map φ y


/-- Zariski separated presheaves (uniqueness of gluing). -/
class ZariskiSep (X : Space k) : Prop where
  eq_of_locEq {A : CommAlgCat.{0} k} {x y : X A} : LocEq x y → x = y

/-- Zariski sheaves. We use the formulation in terms of covering sieves:
for a subfunctor S of Spec A containing some cover by basic opens, maps from
S to X are the same as maps from Spec A to X. -/
class Zariski (X : Space k) : Prop where
  existsUnique_glue {A : CommAlgCat.{0} k} (S : Subsp (Spec A))
    (h : ZLocal A S.mem) (f : S.space ⟶ X) :
    ∃! x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ, hφ⟩

/-- Locally injective morphism of presheaves -/
def ZarInj (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ ⦃x y : X A⦄, f.app x = f.app y → LocEq x y

/-- Locally surjective morphism of presheaves -/
def ZarSurj (f : X ⟶ Y) : Prop :=
  (Subsp.range f).Covering

/-- Morphism of presheaves which becomes an isomorphism after Zariski
sheafification, characterized by local injectivity and surjectivity. -/
structure ZarEquiv (f : X ⟶ Y) : Prop where
  inj : ZarInj f
  surj : ZarSurj f

end OAI.NumberTheory.Langlands.AG
