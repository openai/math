module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.HasRank

/-!
# Vector bundles and finiteness
-/
@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k}

namespace QC

/-- Finite type quasi-coherent module -/
def IsFinite (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), Module.Finite A (M.obj x)

/-- Finitely presented quasi-coherent module -/
def IsFP (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), Module.FinitePresentation A (M.obj x)

/-- Vector bundle -/
def IsBundle (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), FiniteProjective A (M.obj x)

/-- Vector bundle of rank `n` -/
def HasRank (M : QC X) (n : ℕ) : Prop :=
  ∀ ⦃A⦄ (x : X A), Langlands.HasRank A (M.obj x) n

/-- Line bundle -/
abbrev IsLine (M : QC X) : Prop := M.HasRank 1

variable {M : QC Y} {n : ℕ}

lemma HasRank.isBundle (h : M.HasRank n) : M.IsBundle :=
  fun _ x => (h x).toFiniteProjective

lemma IsFinite.pull (h : M.IsFinite) (f : X ⟶ Y) : ((QC.pull f).obj M).IsFinite :=
  fun _ x => h (f.app x)

lemma IsFP.pull (h : M.IsFP) (f : X ⟶ Y) : ((QC.pull f).obj M).IsFP :=
  fun _ x => h (f.app x)

lemma IsBundle.pull (h : M.IsBundle) (f : X ⟶ Y) : ((QC.pull f).obj M).IsBundle :=
  fun _ x => h (f.app x)

lemma HasRank.pull (h : M.HasRank n) (f : X ⟶ Y) : ((QC.pull f).obj M).HasRank n :=
  fun _ x => h (f.app x)

end QC

/-- Category of vector bundles. Use `E.obj : QC X`, `E.property : E.obj.IsBundle`;
a morphism `f : E ⟶ F` has `f.hom : E.obj ⟶ F.obj`. -/
abbrev Bund (X : Space k) := ObjectProperty.FullSubcategory (C := QC X) QC.IsBundle

/-- Inclusion -/
abbrev Bund.ι (X : Space k) : Bund X ⥤ QC X := ObjectProperty.ι _

/-- Pullback of vector bundles -/
def Bund.pull (f : X ⟶ Y) : Bund Y ⥤ Bund X :=
  ObjectProperty.lift _ (Bund.ι Y ⋙ QC.pull f) fun E => E.property.pull f

@[simp] lemma Bund.pull_obj (f : X ⟶ Y) (E : Bund Y) :
    ((Bund.pull f).obj E).obj = (QC.pull f).obj E.obj := rfl

@[simp] lemma Bund.pull_map (f : X ⟶ Y) {E F : Bund Y} (a : E ⟶ F) :
    ((Bund.pull f).map a).hom = (QC.pull f).map a.hom := rfl

end OAI.NumberTheory.Langlands.AG
