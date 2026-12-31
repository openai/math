module

public import OAI.NumberTheory.Langlands.AG.ChowBasic
public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic

/-!
# Oriented Chow theory data

Add to a bivariant Chow theory: predicates for flatness/smoothness
and flat pull orientation, and Chern classes. This interface is
lightweight; properties will be specified separately.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)]

/-- Flat and Chern data. -/
class Orientation where
  isFlat : ∀ {X Y : Space k}, (X ⟶ Y) → ℕ → Prop
  isSmooth : ∀ {X Y : Space k}, (X ⟶ Y) → ℕ → Prop
  flat : ∀ {X Y : Space k} (f : X ⟶ Y), Op f
  chern : ∀ {X : Space k}, QC X → ℕ → A X

variable {k} [Orientation k] {X Y : Space k}

/-- Flat, of relative pure dimension `d`, in a sense suitable for the
bivariant theory. Intended to include arbitrary base changes and
composites of ordinary such morphisms (among quasi-projective schemes),
also vector bundle and Grassmannian projections etc. We use the
**unperfected** relative geometry: orientations then have their usual
normalization. -/
def BFlat (f : X ⟶ Y) (d : ℕ) : Prop :=
  Orientation.isFlat f d

/-- Smooth, of relative pure dimension `d`, analogously to `BFlat`. -/
def BSmooth (f : X ⟶ Y) (d : ℕ) : Prop :=
  Orientation.isSmooth f d

/-- Flat orientation (specified for `BFlat` morphisms). -/
def flatOp (f : X ⟶ Y) : Op f :=
  Orientation.flat f

/-- Chern class (specified for vector bundles). -/
def chern (E : QC X) (i : ℕ) : A X :=
  Orientation.chern E i

/-- First Chern class of a line. -/
def c1 (L : QC.Line X) : A X :=
  chern L.sheaf 1

end OAI.NumberTheory.Langlands.AG
