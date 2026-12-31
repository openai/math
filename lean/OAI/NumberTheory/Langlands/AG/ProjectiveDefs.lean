module

public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Projective morphisms

We use proper (resp. finite type) plus existence of a relatively ample line
for projective (resp. quasi-projective). In particular over affine schemes,
this is equivalent to a closed immersion (resp. quasi-compact immersion) in
finite projective space. Absolute versions by testing `Space.toPt X`.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Projective morphism (one relatively ample line on all of X). -/
structure ProjMap (f : X ⟶ Y) : Prop where
  proper : Proper f
  exists_relAmple : ∃ L, RelAmple f L

/-- Quasi-projective morphism (includes finite type). -/
structure QuasiProjMap (f : X ⟶ Y) : Prop where
  finiteType : FiniteType f
  exists_relAmple : ∃ L, RelAmple f L

/-- Projective over every affine. Not necessarily local in the Zariski topology. -/
def LocProjMap (f : X ⟶ Y) : Prop :=
  Relative (fun g ↦ ProjMap g) f

variable {f : X ⟶ Y} {L : QC.Line X}

lemma ProjMap.finiteType (h : ProjMap f) : FiniteType f := h.proper.finiteType

lemma ProjMap.quasiProjMap (h : ProjMap f) : QuasiProjMap f :=
  ⟨h.finiteType, h.exists_relAmple⟩

lemma QuasiProjMap.exists_ample (h : QuasiProjMap f) (hY : IsAffine Y) :
    ∃ L : QC.Line X, Ample L :=
  h.exists_relAmple.imp (fun _ h ↦ h.ample hY)

lemma ProjMap.exists_ample (h : ProjMap f) (hY : IsAffine Y) :
    ∃ L : QC.Line X, Ample L :=
  h.quasiProjMap.exists_ample hY

lemma RelAmple.test (h : RelAmple f L) {A} (j : Spec A ⟶ Y) :
    Ample (L.pull (pb.fst f j)) :=
  h (pb.isPullback f j) (.spec _)

lemma RelAmple.pb_snd (h : RelAmple f L) (j : Z ⟶ Y) :
    RelAmple (pb.snd f j) (L.pull (pb.fst f j)) :=
  h.base (pb.isPullback f j)

lemma RelAmple.pb_fst (h : RelAmple f L) (j : Z ⟶ Y) :
    RelAmple (pb.fst j f) (L.pull (pb.snd j f)) :=
  h.base (pb.isPullback j f).flip

lemma RelAmple.representable (h : RelAmple f L) : Representable f :=
  fun _ _ _ _ _ s ↦ (h s (.spec _)).isScheme

lemma RelAmple.of_spec (h : ∀ {A} {T : Space k} {g : T ⟶ X} {f' : T ⟶ Spec A} {j : Spec A ⟶ Y},
    IsPullback g f' f j → Ample (L.pull g)) : RelAmple f L := by
  rintro T Z g f' j s ⟨A, ⟨e⟩⟩
  exact h (f' := f' ≫ e.inv) (j := e.hom ≫ j) (by
    have t : IsPullback (𝟙 T) (f' ≫ e.inv) f' e.hom := .of_horiz_isIso ⟨by simp⟩
    simpa only [Category.id_comp] using t.paste_horiz s)

/-- Convenience class for quasi-projectivity (including finite type). -/
class QP (X : Space k) : Prop extends QcSepScheme X where
  quasiProjMap : QuasiProjMap (toPt X)

lemma QP.finiteType (X : Space k) [QP X] : FiniteType (toPt X) :=
  QP.quasiProjMap.finiteType

lemma QP.exists_ample (X : Space k) [QP X] : ∃ L : QC.Line X, Ample L :=
  QP.quasiProjMap.exists_ample ⟨_, ⟨(ptIso k).symm⟩⟩

end OAI.NumberTheory.Langlands.AG
