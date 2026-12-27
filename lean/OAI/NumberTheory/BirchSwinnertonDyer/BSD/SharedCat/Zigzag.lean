module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge

/-!
# Zigzags of quasi-isomorphisms

`QRel`, `DQRel` are defined in `Basic`. We work with strict diagrams
and zigzags of natural transformations (not merely objectwise zigzags).
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {D : Type*} [Category* D] [Abelian D]
  {J : Type*} [Category* J] {J' : Type*} [Category* J']

namespace QRel

variable {K L : CochainComplex C ℤ} (h : QRel K L)

include h

lemma homology (n) : Nonempty (K.homology n ≅ L.homology n) := by
  induction h with
  | step f hf => exact ⟨asIso (homologyMap f n)⟩
  | symm _ h => exact h.map Iso.symm
  | trans _ _ h k => exact ⟨h.some ≪≫ k.some⟩

/-- A choice of cohomology isomorphism. Not necessarily coherent with other choices. -/
def homologyIso (n) : K.homology n ≅ L.homology n := (h.homology n).some

lemma exactAt (n) : K.ExactAt n ↔ L.ExactAt n := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact ⟨fun hz => hz.of_iso (h.homologyIso n).symm, fun hz => hz.of_iso (h.homologyIso n)⟩

lemma acyclic : K.Acyclic ↔ L.Acyclic := forall_congr' h.exactAt

lemma isLE (n) : K.IsLE n ↔ L.IsLE n := by simp only [isLE_iff, h.exactAt]
lemma isGE (n) : K.IsGE n ↔ L.IsGE n := by simp only [isGE_iff, h.exactAt]

lemma map (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
    (hF : ∀ {A B} (f : A ⟶ B), QuasiIso f → QuasiIso (F.map f)) :
    QRel (F.obj K) (F.obj L) := by
  induction h with
  | step f hf => exact .step _ (hF f hf)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

lemma base (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    QRel ((F.mapHomologicalComplex _).obj K) ((F.mapHomologicalComplex _).obj L) :=
  h.map _ fun _ _ => inferInstance

lemma shift (n : ℤ) : QRel (K⟦n⟧) (L⟦n⟧) :=
  h.map _ fun _ _ => inferInstance

end QRel

namespace DQRel

variable {X Y : ChDiagram J C} (h : DQRel X Y)

include h

lemma homology (n) :
    Nonempty (X ⋙ homologyFunctor C _ n ≅ Y ⋙ homologyFunctor C _ n) := by
  induction h with
  | step f hf =>
    have : IsIso (Functor.whiskerRight f (homologyFunctor C _ n)) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
      intro j
      change IsIso (homologyMap (f.app j) n)
      infer_instance
    exact ⟨asIso (Functor.whiskerRight f (homologyFunctor C _ n))⟩
  | symm _ h => exact h.map Iso.symm
  | trans _ _ h k => exact ⟨h.some ≪≫ k.some⟩

/-- A choice of cohomology diagram isomorphism. -/
def homologyIso (n) : X ⋙ homologyFunctor C _ n ≅ Y ⋙ homologyFunctor C _ n :=
  (h.homology n).some

/-- Components of `homologyIso`. -/
def homologyApp (n) (j : J) : (X.obj j).homology n ≅ (Y.obj j).homology n :=
  (h.homologyIso n).app j

@[reassoc]
lemma homologyApp_naturality (n) {i j : J} (f : i ⟶ j) :
    homologyMap (X.map f) n ≫ (h.homologyApp n j).hom =
      (h.homologyApp n i).hom ≫ homologyMap (Y.map f) n :=
  (h.homologyIso n).hom.naturality f

lemma map_zero (n) {i j : J} (f : i ⟶ j) :
    homologyMap (X.map f) n = 0 ↔ homologyMap (Y.map f) n = 0 := by
  rw [← cancel_mono (h.homologyApp n j).hom, zero_comp,
    ← cancel_epi (h.homologyApp n i).hom, comp_zero,
    homologyApp_naturality]

lemma quasiIsoAt_map (n) {i j : J} (f : i ⟶ j) :
    QuasiIsoAt (X.map f) n ↔ QuasiIsoAt (Y.map f) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms C).arrow_mk_iso_iff (Arrow.isoMk
    (h.homologyApp n i) (h.homologyApp n j) (h.homologyApp_naturality n f).symm)

lemma quasiIso_map {i j : J} (f : i ⟶ j) : QuasiIso (X.map f) ↔ QuasiIso (Y.map f) := by
  simp only [quasiIso_iff, h.quasiIsoAt_map]

lemma map (F : ChDiagram J C ⥤ ChDiagram J' D)
    (hF : ∀ {A B : ChDiagram J C} (f : A ⟶ B), (∀ j, QuasiIso (f.app j)) →
      ∀ k, QuasiIso ((F.map f).app k)) :
    DQRel (F.obj X) (F.obj Y) := by
  induction h with
  | step f hf => exact .step _ (hF f hf)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

lemma eval (F : ChDiagram J C ⥤ CochainComplex D ℤ)
    (hF : ∀ {A B : ChDiagram J C} (f : A ⟶ B), (∀ j, QuasiIso (f.app j)) → QuasiIso (F.map f)) :
    QRel (F.obj X) (F.obj Y) := by
  induction h with
  | step f hf => exact .step _ (hF f hf)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

lemma right (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
    (hF : ∀ {A B} (f : A ⟶ B), QuasiIso f → QuasiIso (F.map f)) :
    DQRel (X ⋙ F) (Y ⋙ F) :=
  h.map ((Functor.whiskeringRight J _ _).obj F) (fun _ hf j => hF _ (hf j))

lemma base (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    DQRel (X ⋙ F.mapHomologicalComplex _) (Y ⋙ F.mapHomologicalComplex _) :=
  h.right _ fun _ _ => inferInstance

lemma shift (n : ℤ) :
    DQRel (X ⋙ CategoryTheory.shiftFunctor _ n) (Y ⋙ CategoryTheory.shiftFunctor _ n) :=
  h.right _ fun _ _ => inferInstance

end DQRel

namespace Reduce

open ComplexShape

variable (C) in
/-- Smart truncation ≤. -/
abbrev trunc (n : ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (embeddingUpIntLE n).truncLEFunctor C

variable (C) in
/-- First leg: map from smart truncation. -/
abbrev incl (n : ℤ) : trunc C n ⟶ 𝟭 _ :=
  (embeddingUpIntLE n).ιTruncLENatTrans C

variable (C) in
/-- Single complex on cohomology. -/
abbrev point (n : ℤ) := homologyFunctor C (up ℤ) n ⋙ single C (up ℤ) n

variable (K : CochainComplex C ℤ) (n : ℤ)

/-- Projection to single complex. -/
def proj : K.truncLE n ⟶ (single C _ n).obj (K.homology n) :=
  (K.truncLE n).upperEdge n ≫ (single C _ n).map (homologyMap (K.ιTruncLE n) n)

lemma proj_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    CochainComplex.truncLEMap f n ≫ proj L n = proj K n ≫ (single C _ n).map (homologyMap f n) := by
  simp only [proj, upperEdge_naturality, ← Category.assoc]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← homologyMap_comp, ← homologyMap_comp, CochainComplex.ιTruncLE_naturality]

variable (C) in
/-- Second leg: map to single complex. -/
def toPoint (n) : trunc C n ⟶ point C n where
  app K := proj K n
  naturality _ _ := proj_naturality n

lemma qi_incl (h : K.IsLE n) : QuasiIso ((incl C n).app K) :=
  (quasiIso_ιTruncLE_iff K n).mpr h

lemma qi_proj (h : K.IsGE n) : QuasiIso (proj K n) := by
  have : (K.truncLE n).IsGE n := by
    rw [isGE_iff]
    intro i hi
    have := K.quasiIsoAt_ιTruncLE n i hi.le
    exact (exactAt_iff_of_quasiIsoAt (K.ιTruncLE n) i).mpr (K.exactAt_of_isGE n _ hi)
  have := (K.truncLE n).quasiIso_upperEdge n
  unfold proj
  infer_instance

lemma qi_toPoint (h : K.IsGE n) : QuasiIso ((toPoint C n).app K) :=
  qi_proj K n h

@[reassoc]
lemma homologyMap_proj :
    homologyMap (proj K n) n ≫ (singleObjHomologySelfIso _ n _).hom =
      homologyMap (K.ιTruncLE n) n := by
  rw [proj, homologyMap_comp, Category.assoc, singleObjHomologySelfIso_hom_naturality,
    homologyMap_upperEdge, Iso.inv_hom_id_assoc]

end Reduce

lemma QRel.single (K : CochainComplex C ℤ) (n) (h : K.IsGE n) (h' : K.IsLE n) :
    QRel K ((single C _ n).obj (K.homology n)) :=
  .trans (.symm (.step _ (Reduce.qi_incl K n h'))) (.step _ (Reduce.qi_proj K n h))

lemma DQRel.single (X : ChDiagram J C) (n)
    (h : ∀ j, (X.obj j).IsGE n) (h' : ∀ j, (X.obj j).IsLE n) :
    DQRel X (X ⋙ homologyFunctor C _ n ⋙ single C _ n) :=
  .trans
    (.symm (.step (Functor.whiskerLeft X (Reduce.incl C n))
      (fun j => Reduce.qi_incl _ _ (h' j))))
    (.step (Functor.whiskerLeft X (Reduce.toPoint C n))
      (fun j => Reduce.qi_toPoint _ _ (h j)))

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
