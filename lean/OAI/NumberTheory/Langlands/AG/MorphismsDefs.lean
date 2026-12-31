module

public import OAI.NumberTheory.Langlands.AG.MorphismsRelative
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import Mathlib.RingTheory.FinitePresentation

/-!
# Morphism predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Representable (by schemes). Each pullback over an affine is a scheme. -/
def Representable (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => IsScheme X) f

/-- Each pullback over an affine is a Zariski sheaf. -/
def RelZariski (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => Zariski X) f

/-- Representable by affines. -/
def Affine (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => IsAffine X) f

/-- Predicate on ring homomorphisms. -/
abbrev RingProperty :=
  ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop

/-- Affine, with a ring property on all affine base changes. -/
structure AffineWith (P : RingProperty) (f : X ⟶ Y) : Prop where
  affine : Affine f
  ring : ∀ ⦃A B : CommAlgCat.{0} k⦄ ⦃φ : A ⟶ B⦄ ⦃i j⦄,
    IsPullback i (Spec.map φ) f j → P φ.hom.toRingHom

/-- Closed immersion: affine defined on affine base changes by surjections. -/
abbrev ClosedImm (f : X ⟶ Y) : Prop :=
  AffineWith (fun φ => Function.Surjective φ) f

/-- Finite morphism. -/
abbrev FiniteMap (f : X ⟶ Y) : Prop :=
  AffineWith RingHom.Finite f


/-- Integral morphism. -/
abbrev IntegralMap (f : X ⟶ Y) : Prop :=
  AffineWith RingHom.IsIntegral f

variable (k) in
/-- A ring property on every affine chart, for a space over an affine. -/
def OnCharts (P : RingProperty) : RelProperty k :=
  fun {A X} f => ∀ ⦃B⦄ (x : X B), IsChart x →
    P (show A ⟶ B from f.app x).hom.toRingHom

/-- Representable, with a ring property on all affine charts after all
affine base changes. -/
structure Locally (P : RingProperty) (f : X ⟶ Y) : Prop where
  representable : Representable f
  charts : Relative (OnCharts k P) f

/-- Locally of finite type -/
abbrev LocallyFiniteType (f : X ⟶ Y) : Prop :=
  Locally RingHom.FiniteType f

/-- Locally of finite presentation -/
abbrev LocallyFinitePresentation (f : X ⟶ Y) : Prop :=
  Locally RingHom.FinitePresentation f

/-- Quasi-compact space: finitely many maps from affines, jointly surjective
on underlying points. Stronger than compactness of the underlying topology
in general; equivalent for schemes. -/
def IsQuasiCompact (X : Space k) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A : ι → CommAlgCat.{0} k) (x : ∀ i, X (A i)),
    ∀ t : X.Pt, ∃ i, t ∈ Set.range (point (x i))

/-- Quasi-compact morphism. -/
def QuasiCompact (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => IsQuasiCompact X) f


/-- Universally closed: closed on points after all affine base changes. -/
def UniversallyClosed (f : X ⟶ Y) : Prop :=
  Relative (fun g => IsClosedMap (ptMap g)) f

/-- Diagonal morphism -/
def Space.diagonal (f : X ⟶ Y) : X ⟶ pb f f :=
  pb.lift (𝟙 X) (𝟙 X) rfl

@[simp] lemma Space.diagonal_app (f : X ⟶ Y) {A} (x : X A) :
    (diagonal f).app x = ⟨(x,x),rfl⟩ := rfl

/-- Separated: closed diagonal. -/
structure Separated (f : X ⟶ Y) : Prop where
  diagonal : ClosedImm (Space.diagonal f)

/-- Quasi-separated: quasi-compact diagonal. -/
structure QuasiSeparated (f : X ⟶ Y) : Prop where
  diagonal : QuasiCompact (Space.diagonal f)

/-- Finite type -/
structure FiniteType (f : X ⟶ Y) : Prop where
  locallyFiniteType : LocallyFiniteType f
  quasiCompact : QuasiCompact f

/-- Finite presentation -/
structure FinitePresentation (f : X ⟶ Y) : Prop where
  locallyFinitePresentation : LocallyFinitePresentation f
  quasiCompact : QuasiCompact f
  quasiSeparated : QuasiSeparated f

/-- Proper -/
structure Proper (f : X ⟶ Y) : Prop where
  finiteType : FiniteType f
  separated : Separated f
  universallyClosed : UniversallyClosed f

/-- Immersion in the sense of locally closed immersion. -/
def Immersion (f : X ⟶ Y) : Prop :=
  ∃ (Z : Space k) (i : X ⟶ Z) (j : Z ⟶ Y), ClosedImm i ∧ OpenImm j ∧ i ≫ j = f


/-- A quasi-compact separated scheme. Convenience class. -/
class QcSepScheme (X : Space k) : Prop extends IsScheme X where
  compact : CompactSpace X.Pt
  separated : Separated (toPt X)

attribute [instance] QcSepScheme.compact

end OAI.NumberTheory.Langlands.AG
