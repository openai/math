module

public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
public import OAI.NumberTheory.Langlands.AG.OpenDefs

/-!
# Schemes

We use the standard definition in terms of functor of points. A scheme
over k here is a `Space k` satisfying `IsScheme`. We work over a fixed base,
omitting that qualification. In particular `Space` morphisms are the usual
morphisms over k for schemes.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

open Space

/-- Affine schemes. -/
def IsAffine (X : Space k) : Prop :=
  ∃ A, Nonempty (Spec A ≅ X)

lemma IsAffine.spec (A : CommAlgCat.{0} k) : IsAffine (Spec A) :=
  ⟨A, ⟨Iso.refl _⟩⟩

lemma IsAffine.of_iso {X Y : Space k} (h : IsAffine X) (e : X ≅ Y) : IsAffine Y := by
  obtain ⟨A, ⟨g⟩⟩ := h
  exact ⟨A, ⟨g ≪≫ e⟩⟩

/-- Affine charts, as a predicate on affine points. -/
abbrev IsChart {X : Space k} {A} (x : X A) : Prop :=
  OpenImm (ofPoint x)

/-- Schemes (over k). -/
class IsScheme (X : Space k) : Prop extends Zariski X where
  small : Small.{0} X.Pt
  exists_chart (p : X.Pt) : ∃ (A : _) (x : X A), IsChart x ∧ p ∈ Set.range (point x)

attribute [instance] IsScheme.small


/-- Bundled affine charts. -/
structure Chart (X : Space k) where
  A : CommAlgCat.{0} k
  x : X A
  isChart : IsChart x

variable {X : Space k}

abbrev Chart.ι (c : Chart X) : Spec c.A ⟶ X :=
  ofPoint c.x

lemma Chart.openImm (c : Chart X) : OpenImm c.ι := c.isChart

abbrev Chart.range (c : Chart X) : Set X.Pt := Set.range (point c.x)

lemma Chart.range_ptMap (c : Chart X) : Set.range (ptMap c.ι) = c.range :=
  range_ptMap_ofPoint _

lemma IsChart.isOpen_range {A} {x : X A} (h : IsChart x) : IsOpen (Set.range (point x)) :=
  range_ptMap_ofPoint x ▸ OpenImm.isOpen h

lemma Chart.isOpen_range (c : Chart X) : IsOpen c.range :=
  c.isChart.isOpen_range

lemma Chart.cover [IsScheme X] (p : X.Pt) : ∃ c : Chart X, p ∈ c.range := by
  obtain ⟨A, x, h, e⟩ := IsScheme.exists_chart p
  exact ⟨⟨A, x, h⟩, e⟩

end OAI.NumberTheory.Langlands.AG
