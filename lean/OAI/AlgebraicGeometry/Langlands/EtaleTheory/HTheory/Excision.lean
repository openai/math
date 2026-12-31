module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalTheory
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

/-!
# Projective bundle and excision interfaces for diagonal duality

We will construct diagonal classes on smooth proper connected X, dim d>0,
via a `Resolution` of the diagonal (a blowup, though the universal property
is not needed). Projective bundle formula supplies coordinates on the exceptional
divisor; the excision formula identifies pullback along the blowup.

`HasResolutions K`: diagonal resolutions exist, a purely geometric input.
`DRLaws`: combined input for a filtered theory in comparison; includes
existence of diagonal resolutions satisfying excision.
In the étale case we will deduce excision on *any* diagonal resolution;
see `EtaleLaws`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]

/-- Iso over an open, by lifting property. -/
def IsoOver {X Y : Space ℤ} (f : X ⟶ Y) (s : Set Y.Pt) : Prop :=
  ∀ ⦃W : Space ℤ⦄ (g : W ⟶ Y), Set.range (ptMap g) ⊆ s → ∃! a : W ⟶ X, a ≫ f = g

abbrev proj (K : Type) [Field K] (d : ℕ) : Over (spec K) :=
  Over.mk (ProjSpace.π (spec K) (Fin d))

abbrev projO (K : Type) [Field K] (d : ℕ) : Pic (proj K d).left :=
  (ProjSpace.O1 _ _).cls

/-- Pair locally isomorphic to projective space with O(1). -/
def IsPB (d : ℕ) {X Y : Over (spec K)} (f : X ⟶ Y) (l : Pic X.left) : Prop :=
  ∀ y : Y.left.Pt,
    ∃ (U V : Space ℤ) (i : U ⟶ X.left) (p : U ⟶ V) (j : V ⟶ Y.left)
        (q : U ⟶ (proj K d).left),
      OpenImm j ∧ y ∈ Set.range (ptMap j) ∧ IsPullback i p f.left j ∧
      IsPullback q p (proj K d).hom (j ≫ Y.hom) ∧ Pic.pull i l = Pic.pull q (projO K d)

/-- Geometric data needed from a blowup. -/
structure Resolution (d : ℕ) {Z Y : Over (spec K)} (i : Z ⟶ Y) where
  B : Over (spec K)
  E : Over (spec K)
  π : B ⟶ Y
  j : E ⟶ B
  p : E ⟶ Z
  I : QIdeal Y.left
  s : Stamp B.left
  spB : SP B
  spE : SP E
  sq : IsPullback j.left p.left π.left i.left
  defines : I.Defines i.left
  isoOver : IsoOver π.left I.good
  ideal : s.ideal = I.pull π.left
  pb : IsPB d p (Pic.pull j.left s.L.cls)

lemma Resolution.w {d : ℕ} {Z Y : Over (spec K)} {i : Z ⟶ Y} (ρ : Resolution d i) :
    ρ.j ≫ ρ.π = ρ.p ≫ i :=
  Over.OverMorphism.ext ρ.sq.w

/-- Geometry of the nontrivial diagonal case. No fixed choices. -/
structure Diagonal (d : ℕ) {X Y : Over (spec K)} (l r : Y ⟶ X) (i : X ⟶ Y) : Prop where
  pos : 0 < d
  spX : SP X
  spY : SP Y
  connected : ConnectedSpace X.left.Pt
  dim_eq : dim X.left = d
  sq : IsPullback l.left r.left X.hom X.hom
  left : i ≫ l = 𝟙 X
  right : i ≫ r = 𝟙 X

def HasResolutions (K : Type) [Field K] : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃X Y : Over (spec K)⦄ ⦃l r : Y ⟶ X⦄ ⦃i : X ⟶ Y⦄,
    Diagonal d l r i → Nonempty (Resolution d i)

variable (T : HTheory K R)

/-- Descent of cohomology across an abstract blowup square,
in a case where no boundary terms are necessary. -/
structure Descent {B E Z Y : Over (spec K)} (π : B ⟶ Y) (j : E ⟶ B) (p : E ⟶ Z) :
    Prop where
  injective (n) : Function.Injective (T.pull π n)
  lift {n} (x : T.H B n) (a : T.H Z n) :
    T.pull j n x = T.pull p n a → ∃ y, T.pull π n y = x

def Kills {B E : Over (spec K)} (j : E ⟶ B) (s : Stamp B.left) : Prop :=
  ∀ ⦃m n : ℕ⦄ (e : m + 2 = n) (x : T.H B m), T.pull j m x = 0 →
    (T.H B).cup e x (T.c B s.L.cls) = 0

structure Excises {d : ℕ} {Z Y : Over (spec K)} {i : Z ⟶ Y} (ρ : Resolution d i) :
    Prop where
  descent : T.Descent ρ.π ρ.j ρ.p
  kills : T.Kills ρ.j ρ.s

def Bundles : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃X Y : Over (spec K)⦄ ⦃f : X ⟶ Y⦄ ⦃l : Pic X.left⦄,
    0 < d → SP X → SP Y → IsPB d f l → GAlg.PowerBasis (T.pull f) d (T.c X l)

def FilteredBundles (F : T.Filtration) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃X Y : Over (spec K)⦄ ⦃f : X ⟶ Y⦄ ⦃l : Pic X.left⦄,
    0 < d → SP X → SP Y → IsPB d f l →
    ∀ (b : GAlg.PowerBasis (T.pull f) d (T.c X l)) ⦃n a x⦄, x ∈ F X n a →
    ∀ s : GAlg.PSlot d n, b.coord x s ∈ F Y s.j (a - s.i.val)

structure DRLaws (F : T.Filtration) : Prop where
  basic : T.Basic
  filtered : T.Filtered F
  bundles : T.Bundles
  filteredBundles : T.FilteredBundles F
  excision {d : ℕ} {X Y : Over (spec K)} {l r : Y ⟶ X} {i : X ⟶ Y}
    (h : Diagonal d l r i) :
    ∃ ρ : Resolution d i, T.Excises ρ ∧ T.Reflects F ρ.π

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
