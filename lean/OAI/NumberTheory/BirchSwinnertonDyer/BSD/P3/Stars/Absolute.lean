module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute

/-!
# Absolute system tests (additive)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable {X Y : Subtype p ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

def SplitShrink (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B), A.val.face = B.val.face → A.val.root = B.val.root →
    IsSplitEpi (X.map f)

/-- Subdivision with split epimorphic shrinking. -/
structure Placid (X : Subtype p ⥤ C) : Prop extends Subdivision X where
  split : SplitShrink X

section
variable [Preadditive C] [HasFiniteBiproducts C] [LinearOrder ι]

def AbsShrink (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃J⦄ (e : Shrinking p J) (n : ℤ), 0 < n →
    AbsoluteExactAt ((cubeFr J).cochain (e.diagram X)) n

def AbsInsert (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ ⦃J⦄ (e : Insertion p J), e.Large ℓ bw → ∀ n : ℤ, n < J.card →
    AbsoluteExactAt ((cubeFr J).cochain (e.diagram X)) n

structure Abs12 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop extends Subdivision X where
  shrink : AbsShrink X
  insert : AbsInsert X ℓ bw

structure Abs13 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop extends Placid X where
  insert : AbsInsert X ℓ bw

end

lemma SplitShrink.epic (h : SplitShrink X) : EpicShrink X := by
  intro A B f a r
  have := h f a r
  infer_instance

section
variable [Abelian C] [LinearOrder ι]
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

lemma AbsShrink.acyclic (h : AbsShrink X) : AcyclicShrink X :=
  fun _ e n hn => (h e n hn).exactAt

lemma AbsInsert.acyclic (h : AbsInsert X ℓ bw) : AcyclicInsert X ℓ bw :=
  fun _ e r n hn => (h e r n hn).exactAt

lemma Abs12.tests12 (h : Abs12 X ℓ bw) : Tests12 X ℓ bw :=
  ⟨h.toSubdivision,h.shrink.acyclic,h.insert.acyclic⟩

lemma Abs13.tests13 (h : Abs13 X ℓ bw) : Tests13 X ℓ bw :=
  ⟨h.toSubdivision,h.split.epic,h.insert.acyclic⟩

end

lemma SplitShrink.transport (h : SplitShrink X) (e : X ≅ Y) : SplitShrink Y := by
  intro A B f a r
  have := h f a r
  rw [← Iso.inv_hom_id_assoc (e.app A) (Y.map f),
    show (e.app A).hom ≫ _ = X.map f ≫ (e.app B).hom from (e.hom.naturality f).symm]
  infer_instance

lemma SplitShrink.restrict (h : SplitShrink X) (le : q ≤ p) :
    SplitShrink ((restrict le).obj X) :=
  fun _ _ f => h ((widenFunctor le).map f)

lemma SplitShrink.of_fixed (h : ∀ i, SplitShrink (atRoot X i)) : SplitShrink X := by
  intro A B f a r
  exact h A.val.root (A:=⟨_,A.property,rfl⟩) (B:=⟨_,B.property,r.symm⟩)
    (homOfLE (leOfHom f)) a r

lemma SplitShrink.map (h : SplitShrink X) {D : Type u'} [Category.{v'} D] (U : C ⥤ D) :
    SplitShrink (X ⋙ U) := by
  intro A B f a r
  have := h f a r
  exact inferInstanceAs (IsSplitEpi (U.map _))

lemma Placid.transport (h : Placid X) (e : X ≅ Y) : Placid Y :=
  ⟨h.toSubdivision.transport e,h.split.transport e⟩

lemma Placid.restrict (h : Placid X) (le : q ≤ p) :
    Placid ((restrict le).obj X) :=
  ⟨h.toSubdivision.restrict le,h.split.restrict le⟩

lemma Placid.of_fixed (h : ∀ i, Placid (atRoot X i)) : Placid X :=
  ⟨.of_fixed (fun i => (h i).toSubdivision),.of_fixed (fun i => (h i).split)⟩

variable [Preadditive C] [HasFiniteBiproducts C] [LinearOrder ι]

lemma AbsShrink.transport (h : AbsShrink X) (f : X ≅ Y) : AbsShrink Y :=
  fun J e n hn => (h e n hn).of_equiv (.ofIso
    ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft e.stars f.symm)))

lemma AbsShrink.restrict (h : AbsShrink X) (le : q ≤ p) :
    AbsShrink ((restrict le).obj X) :=
  fun _ e => h (e.relax le)

lemma AbsShrink.of_fixed (h : ∀ i, AbsShrink (atRoot X i)) :
    AbsShrink X :=
  fun _ e => h e.base.root e.fixed

lemma AbsInsert.transport (h : AbsInsert X ℓ bw) (f : X ≅ Y) : AbsInsert Y ℓ bw :=
  fun J e r n hn => (h e r n hn).of_equiv (.ofIso
    ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft e.stars f.symm)))

lemma AbsInsert.restrict (h : AbsInsert X ℓ bw) (le : q ≤ p) :
    AbsInsert ((restrict le).obj X) ℓ bw :=
  fun _ e => h (e.relax le)

lemma AbsInsert.of_fixed (h : ∀ i, AbsInsert (atRoot X i) ℓ bw) :
    AbsInsert X ℓ bw :=
  fun _ e => h e.base.root e.fixed

lemma AbsInsert.weaken (h : AbsInsert X ℓ bw) {ℓ' bw'} (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    AbsInsert X ℓ' bw' :=
  fun _ e he => h e (fun i hi => (he i hi).mono l (b i))

lemma Abs12.transport (h : Abs12 X ℓ bw) (f : X ≅ Y) : Abs12 Y ℓ bw :=
  ⟨h.toSubdivision.transport f,h.shrink.transport f,h.insert.transport f⟩

lemma Abs12.restrict (h : Abs12 X ℓ bw) (le : q ≤ p) :
    Abs12 ((restrict le).obj X) ℓ bw :=
  ⟨h.toSubdivision.restrict le,h.shrink.restrict le,h.insert.restrict le⟩

lemma Abs12.weaken (h : Abs12 X ℓ bw) {ℓ' bw'} (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    Abs12 X ℓ' bw' :=
  ⟨h.toSubdivision,h.shrink,h.insert.weaken l b⟩

lemma Abs12.of_fixed (h : ∀ i, Abs12 (atRoot X i) ℓ bw) :
    Abs12 X ℓ bw :=
  ⟨.of_fixed (fun i => (h i).toSubdivision),
   .of_fixed (fun i => (h i).shrink),
   .of_fixed (fun i => (h i).insert)⟩

lemma Abs13.transport (h : Abs13 X ℓ bw) (f : X ≅ Y) : Abs13 Y ℓ bw :=
  ⟨h.toPlacid.transport f,h.insert.transport f⟩

lemma Abs13.restrict (h : Abs13 X ℓ bw) (le : q ≤ p) :
    Abs13 ((restrict le).obj X) ℓ bw :=
  ⟨h.toPlacid.restrict le,h.insert.restrict le⟩

lemma Abs13.weaken (h : Abs13 X ℓ bw) {ℓ' bw'} (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    Abs13 X ℓ' bw' :=
  ⟨h.toPlacid,h.insert.weaken l b⟩

lemma Abs13.of_fixed (h : ∀ i, Abs13 (atRoot X i) ℓ bw) :
    Abs13 X ℓ bw :=
  ⟨.of_fixed (fun i => (h i).toPlacid),
   .of_fixed (fun i => (h i).insert)⟩


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
