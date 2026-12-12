import OAI.CategoryTheory.DG.LabelledComparison
import OAI.CategoryTheory.DG.NullaryGeneration
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.CouponArray.FullFaithfulness
import OAI.Geometry.Skein.CouponArray.TraceDetection

/-!
Comparing the bar and spatial diagrams gives a canonical identification of their labels and trace
data.
-/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

variable {X Y : SpatialAlgebra.Diagram (Rectangles H)} {s : IsLocal X} {t : IsLocal Y}
variable {x y : MarkedArrays v H}

private lemma line (A : SpatialAlgebra.Algebra (Rectangles .plain)) (f : x ⟶ y) (j)
    (F : LaxLabels.{w} MarkedDG) (a : ∀ i, F.obj (A.cat (x.layoutFamily.edgeColor i))) :
    (cellMap ((barActionAlgebra v).obj A) f j).evalLabels F a =
      (A.partialAction (v.undecoratedOp f.actsOn j)).evalLabels F
        (fun i => F.map (A.pull (x.layoutFamily.edgeColor i) f.base) (a i)) := by
  rw [cellMap_toArrow, ArrayAction.undecoratedOp, Operation.shift, Algebra.partialAction_sub,
      SupportedMap.sub_evalLabels]
  simp only [Algebra.partialAction_var, SupportedMap.var_evalLabels]
  rfl

private lemma inclusionAt_pull (s : IsLocal X) (c : EdgeColor P) (r : Q ⟶ P) :
    (bareIsLocal s).algebra.pull c r ≫ inclusionAt s (c.pull r) =
      inclusionAt s c ≫ s.algebra.pull (H.trivialDecoration.color c) r := by
  have e := congrArg MarkedDG.strict (H.trivialDecoration.fiberMap_pull X c r)
  rw [MarkedDG.strict_comp, MarkedDG.strict_comp] at e
  exact e

private lemma inclusionAt_commSquare (d : DecorationInvariant s.algebra) (f : x ⟶ y) (j) :
    (cellMap (bareBarAction v s) f j).CommSquare (s.algebra.componentAction f j)
      (fun i => inclusionAt s (x.layoutFamily.edgeColor i))
        (inclusionAt s (y.layoutFamily.edgeColor j)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F a
  have k : s.algebra.partialAction (f.cellOp j) =
      s.algebra.partialAction (H.trivialDecoration.operation (v.undecoratedOp f.actsOn j)) :=
    d.partialAction _
  erw [line (bareIsLocal s).algebra f j, Algebra.componentAction_toArrow, k,
      (inclusionAt_sq s (v.undecoratedOp _ j)).evalLabels]
  congr 1
  funext i
  erw [← F.map_comp, ← F.map_comp, inclusionAt_pull]
  rfl

private lemma compatible (v : ArrayAction) (d : DecorationInvariant s.algebra) :
    MarkedDiagram.Compatible (A := barDiagram (bareBarAction v s) H)
      (s.algebra.strong_contextAction v)
      (fun x i => inclusionAt s (x.layoutFamily.edgeColor i)) where
  point _ _ _ := MarkedDG.point_ext rfl
  op f j := by
    rw [barDiagram_op, Algebra.contextAction_op]
    exact (sq_iff ..).mp (inclusionAt_commSquare d f j)

def compareDiagrams (v : ArrayAction) (d : DecorationInvariant s.algebra) :
    barDiagram (bareBarAction v s) H ⟶ s.algebra.contextAction v :=
  MarkedDiagram.lift _ _ (compatible v d)

lemma compareDiagrams_letter (d : DecorationInvariant s.algebra) (x : MarkedArrays v H) (i) :
    (compareDiagrams v d).singleton x i = inclusionAt s (x.layoutFamily.edgeColor i) :=
  MarkedDiagram.lift_singleton ..

instance (v : ArrayAction) (d : DecorationInvariant s.algebra) : IsIso (compareDiagrams v d) := by
  rw [MarkedDiagram.isIso_iff (strong _ _) (s.algebra.strong_contextAction v)]
  intro x i
  rw [compareDiagrams_letter]
  exact inferInstanceAs (IsIso (inclusionAt s (x.layoutFamily.edgeColor i)))

lemma compareDiagrams_natural (v : ArrayAction) (d : DecorationInvariant s.algebra)
    (d' : DecorationInvariant t.algebra) (f : X ⟶ Y) :
    (diagramFunctor v H).map (bareMapAlgebra v s t f) ≫ compareDiagrams v d' =
      compareDiagrams v d ≫ (s.algebraMap t f).contextAction v := by
  apply MarkedDiagram.Hom.singleton_ext (t.algebra.strong_contextAction v)
  intro x i
  erw [MarkedDiagram.singleton_comp, diagramFunctor_letter, compareDiagrams_letter,
    MarkedDiagram.singleton_comp, compareDiagrams_letter, Algebra.Hom.contextAction_letter]
  have e :=
    congrArg MarkedDG.strict (H.trivialDecoration.fiberMap_map f (x.layoutFamily.edgeColor i))
  rw [MarkedDG.strict_comp, MarkedDG.strict_comp] at e
  exact e

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

def algebraDiagram (v : ArrayAction) (H : Decoration) :
    SpatialAlgebra.Diagram (Rectangles H) ⥤ SplitDiagram (MarkedContext v H) MarkedDG :=
  HasObjectLabels.labelledDiagramFunctor _ ⋙ SplitDiagram.post _ MarkedDG.Q ⋙
    (MarkedArrays.tight_profileFunctor v H).pull MarkedDG

/-- Raw link (no condition on labels). -/
abbrev DiagramIso (A : BarAlgebra v) (F : SpatialAlgebra.Diagram (Rectangles H)) :=
  (barDiagram A H).splitDiagram ≅ (algebraDiagram v H).obj F

variable {A : BarAlgebra v} {F G : SpatialAlgebra.Diagram (Rectangles H)} {s : IsLocal F}
  {t : IsLocal G}

private abbrev realize (v : ArrayAction) (H : Decoration) :=
  MarkedDiagram.realize MarkedDG (MarkedArrays.cellIndex v H)

private lemma decorationInvariant_of_diagramIso (l : DiagramIso A F) (s : IsLocal F) :
    DecorationInvariant s.algebra :=
  let e : barDiagram A H ≅ s.algebra.contextAction v :=
    (MarkedDiagram.fullyFaithful _ _).preimageIso (l ≪≫ (s.contextActionIso v).symm)
  decorationInvariant e.hom

private abbrev realization (v : ArrayAction) (H : Decoration) := diagramFunctor v H ⋙ realize v H

private def fullyFaithful (v : ArrayAction) (H : Decoration) : (realization v H).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful (diagramFunctor v H)).comp
    (MarkedDiagram.fullyFaithful _ _)

private def comparisonIso (v : ArrayAction) (d : DecorationInvariant s.algebra) :
    (realization v H).obj (bareBarAction v s) ≅ (algebraDiagram v H).obj F :=
  (realize v H).mapIso (asIso (compareDiagrams v d)) ≪≫ s.contextActionIso v

private lemma comparisonIso_natural (v : ArrayAction) (d : DecorationInvariant s.algebra)
    (d' : DecorationInvariant t.algebra)
    (f : F ⟶ G) :
    (realization v H).map (bareMapAlgebra v s t f) ≫ (comparisonIso v d').hom =
      (comparisonIso v d).hom ≫ (algebraDiagram v H).map f := by
  let R := realize v H
  change R.map ((diagramFunctor v H).map _) ≫ R.map (compareDiagrams v d') ≫
    (t.contextActionIso v).hom =
    (R.map (compareDiagrams v d) ≫ (s.contextActionIso v).hom) ≫ _
  erw [← R.map_comp_assoc, compareDiagrams_natural v d d', R.map_comp_assoc]
  rw [Category.assoc]
  congr 1
  exact s.contextAction_natural t v f

private def liftIso (l : DiagramIso A F) (s : IsLocal F) : A ≅ bareBarAction v s :=
  (fullyFaithful v H).preimageIso (l ≪≫ (comparisonIso v
        (decorationInvariant_of_diagramIso l s)).symm)

private lemma map_liftIso (l : DiagramIso A F) (s : IsLocal F) :
    (realization v H).map (liftIso l s).hom ≫
      (comparisonIso v (decorationInvariant_of_diagramIso l s)).hom = l.hom := by
  rw [liftIso, Functor.FullyFaithful.preimageIso_hom,
    (fullyFaithful v H).map_preimage, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]

private lemma respects (l : DiagramIso A F) (m : DiagramIso A G) (s : IsLocal F) (t : IsLocal G)
    (f : F ⟶ G) :
    (liftIso l s).hom ≫ bareMapAlgebra v s t f = (liftIso m t).hom ↔
      l.hom ≫ (algebraDiagram v H).map f = m.hom := by
  have e := ((fullyFaithful v H).map_bijective A (bareBarAction v t)).injective
  rw [← e.eq_iff, ← cancel_mono (comparisonIso v (decorationInvariant_of_diagramIso m t)).hom,
      map_liftIso,
    (realization v H).map_comp_assoc, comparisonIso_natural v (decorationInvariant_of_diagramIso l s),
    ← assoc, map_liftIso]

private lemma exists_diagramIso (d : DecorationInvariant s.algebra) (k : A ⟶ bareBarAction v s)
    [IsIso k] :
    ∃ l : DiagramIso A F, (liftIso l s).hom = k := by
  let l := (realization v H).mapIso (asIso k) ≪≫ comparisonIso v d
  refine ⟨l, (fullyFaithful v H).map_injective ?_⟩
  exact (cancel_mono (comparisonIso v d).hom).mp (map_liftIso l s)

open CylinderMovie
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X : TracedAlgebra v o} {T : TestBars}
variable {E D : History o F}

/-- Matching relation between raw links and histories. -/
def Matches (X : TracedAlgebra v o) (s : IsLocal F) (l : DiagramIso X.image F) (E : History o F) :
    Prop :=
  PreservesTrace X (bareTracedAlgebra v s E) (liftIso l s).hom

variable {l : DiagramIso X.image F}

lemma Matches.unique (h : Matches X s l E) (k : Matches X s l D) : E = D :=
  history_eq h k

lemma matches_history (p : MarkedArrays.CouponCriterion v .plain) (X : TracedAlgebra v o)
    (s : IsLocal F) (l : DiagramIso X.image F) : ∃ E, Matches X s l E :=
  matchable p (decorationInvariant_of_diagramIso l s) (liftIso l s).hom

lemma Matches.allowed (h : Matches X s l E) (T : TestBars) : (decoratedCriterion H T X).allow s E :=
  ⟨PreservesTrace.testIso T h⟩

lemma matches_diagramIso (r : Recognizable T X) (h : (decoratedCriterion H T X).allow s E) :
    ∃ l, Matches X s l E := by
  obtain ⟨f, hf⟩ := r.extends_to (bareTracedAlgebra v s E) (Classical.choice h)
  have := hf.iso
  obtain ⟨l, hl⟩ := exists_diagramIso (r.decorationInvariant h) f
  exact ⟨l, by unfold Matches; rw [hl]; exact hf⟩

lemma Matches.kept (r : Recognizable T X) {m : DiagramIso X.image G} {D : History o G}
    (h : Matches X s l E) (k : Matches X t m D) (f : F ⟶ G) :
    E.PreservedBy D f ↔ l.hom ≫ (algebraDiagram v H).map f = m.hom :=
  (r.kept h k f).trans (respects l m s t f)

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! There is a unique map from high labels to low labels and it's an iso. -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

abbrev labels {J : Type} [Category.{0} J] [HasProjections J] (X : SplitDiagram J MarkedDG) :=
  (DiagramLabelling.labels J).obj X

variable (A : BarAlgebra v) (F : SpatialAlgebra.Diagram (Rectangles H))

def labelComparison :
    labels ((algebraDiagram v H).obj F) ⟶ labels (barDiagram A H).splitDiagram where
  app d := ↾(labelAt A d)
  natural h := ConcreteCategory.hom_ext _ _ fun t => (labelAt_map A h t).symm
  unit _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  split c := ConcreteCategory.hom_ext _ _ fun t => labelAt_split A c t

lemma labelComparison_bij (d : MarkedContext v H) :
    Function.Bijective ((labelComparison A F).app d) :=
  bijective_labelAt _ _

lemma unique_extension (v : ArrayAction) (F : SpatialAlgebra.Diagram (Rectangles H)) :
    UniqueNullaryExtension (labels ((algebraDiagram v H).obj F)) (MarkedArrays.W v H) :=
  fun G bij s nat => MarkedContext.unique_extension G (fun x => bij _
      (MarkedContext.w_forgetMarkings x)) s nat

instance : IsIso (labelComparison A F) := by
  have : ∀ d, IsIso ((labelComparison A F).app d) :=
    fun d => (isIso_iff_bijective _).2 (labelComparison_bij A F d)
  exact SplitDiagram.iso_of_iso_apps _

private lemma rigid (f : MarkedContext.labelFunctor v H ⟶ MarkedContext.labelFunctor v H)
    (x : MarkedContext.LabeledContexts v H) :
    f.app x.1 x.2 = x.2 := by
  let fixed (y : MarkedContext.LabeledContexts v H) := f.app y.1 y.2 = y.2
  have forward {y z : MarkedContext.LabeledContexts v H} (g : y ⟶ z) (e : fixed y) : fixed z := by
    change f.app _ _ = _
    exact (congrArg (f.app z.1) g.2.symm).trans ((f.naturality_apply g.1 y.2).trans
      ((congrArg ((MarkedContext.labelFunctor v H).map g.1) e).trans g.2))
  have y : fixed (MarkedContext.unmarked x) := by
    apply forward (MarkedContext.includeMarkings _ (MarkedContext.unmarked_erase _))
    funext i
    exact ((MarkedContext.markedBase_blank _).false
        ((MarkedContext.markedBase (MarkedContext.unmarked x)).underlying.positionEquiv i)).elim
  have e := (f.naturality_apply (MarkedContext.delete x.1) x.2).symm.trans y
  change actOnObjects ((MarkedArrays.profileFunctor v H).map (MarkedContext.delete x.1).underlying)
    (f.app x.1 x.2) =
    actOnObjects ((MarkedArrays.profileFunctor v H).map (MarkedContext.delete x.1).underlying) x.2 at e
  rw [MarkedContext.profileFunctor_delete] at e
  exact e

lemma labelComparison_unique
    (f : labels ((algebraDiagram v H).obj F) ⟶ labels (barDiagram A H).splitDiagram) :
    f = labelComparison A F := by
  rw [← cancel_mono (inv (labelComparison A F)), IsIso.hom_inv_id]
  apply SplitDiagram.Hom.ext
  funext d
  exact ConcreteCategory.hom_ext _ _ fun t =>
    rigid ((SplitDiagram.forget _ _).map (f ≫ inv (labelComparison A F))) {obj := ⟨d⟩, val := t}

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! ## Pointer into the ambient `MarkedContext` restriction -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

variable {F G : SpatialAlgebra.Diagram (Rectangles H)}
attribute [local instance] DGCat.relativeDK

abbrev restrict (v : ArrayAction) (H : Decoration) :
    SpatialAlgebra.Diagram (Rectangles H) ⥤ SplitDiagram (MarkedContext v H) DGCat :=
  (MarkedArrays.tight_profileFunctor v H).pull DGCat

private def nameMap (F : SpatialAlgebra.Diagram (Rectangles H)) : namedDiagram F ⟶ F.named where
  app := (labelInclusion F).named.app
  natural h := (labelInclusion F).named.natural h
  unit e := ((labelInclusion F).named.unit e).trans (comp_id _).symm
  split c := by rw [reflect_split]; exact (labelInclusion F).named.split c

/-- Pointer from high to ambient. -/
def namedInclusion (v : ArrayAction) (F : SpatialAlgebra.Diagram (Rectangles H)) :
    (algebraDiagram v H).obj F ⟶ ((restrict v H).obj F).named :=
  ((MarkedArrays.tight_profileFunctor v H).pull MarkedDG).map (nameMap F)

lemma namedInclusion_natural (v : ArrayAction) (f : F ⟶ G) :
    (algebraDiagram v H).map f ≫ namedInclusion v G = namedInclusion v F ≫
      ((restrict v H).map f).named := by
  apply SplitDiagram.Hom.ext
  funext d
  have h := congrArg (SplitDiagram.name _).map (labelledDiagramMap_labelInclusion f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact congrArg (fun k => k.app ((MarkedArrays.profileFunctor v H).obj d)) h

lemma fullyFaithful_namedInclusion (F : SpatialAlgebra.Diagram (Rectangles H))
    (d : MarkedContext v H) :
    MarkedDG.QuasiFullyFaithful ((namedInclusion v F).app d) :=
  (MarkedDG.Q_qff _).2 (DGCat.qff_inducedInclusion (HasObjectLabels.mark F))

lemma dk_namedInclusion_iff (v : ArrayAction) (F : SpatialAlgebra.Diagram (Rectangles H)) :
    (∀ d, MarkedDG.DKEquivalence ((namedInclusion v F).app d)) ↔ LabelsEssSurj F := by
  rw [← weakEq_labelInclusion]
  constructor
  · intro h x
    obtain ⟨d, rfl⟩ := MarkedArrays.profileFunctor_surjective v H x
    exact (MarkedDG.Q_dk _).mp (h d)
  · exact fun h d => (MarkedDG.Q_dk _).mpr (h _)

section
variable {J K : Type} [SmallCategory J] [SmallCategory K] [HasProjections J] [HasProjections K]
variable {p : J ⥤ K}

private lemma lift_proj (t : PreservesSlots p) {x : J} {a : K} {u : p.obj x ⟶ a} (hu : Projects u) :
    ∃ (b : J) (q : x ⟶ b), Projects q ∧ ∃ e : p.obj b = a, p.map q ≫ eqToHom e = u := by
  obtain ⟨b, q, h, e⟩ := HasProjections.proj_exists x (t.equivalence x ⁻¹' live u)
  refine ⟨b, q, h, HasProjections.proj_unique (t.projects h) hu ?_⟩
  ext i
  obtain ⟨i, rfl⟩ := (t.equivalence x).surjective i
  rw [t.mem_live_map, e]
  rfl

private lemma segal_of (t : PreservesSlots p) (s : Function.Surjective p.obj)
    (F : SplitDiagram K DGCat) (h : (t.pullObj F).Segal) : F.Segal := by
  intro x a b u v c
  obtain ⟨x, rfl⟩ := s x
  obtain ⟨y, k, pk, rfl, e⟩ := lift_proj t c.fst
  obtain ⟨z, m, pm, rfl, e'⟩ := lift_proj t c.snd
  rw [eqToHom_refl, comp_id] at e e'
  subst u v
  have d : Cuts k m := by
    refine ⟨pk, pm, ?_⟩
    ext i
    rw [Set.mem_compl_iff, ← t.mem_live_map, ← t.mem_live_map, c.compl]
    exact Iff.rfl
  exact h d

end

lemma segal_of_restrict (h : ((restrict v H).obj F).Segal) : F.Segal :=
  segal_of (MarkedArrays.tight_profileFunctor v H) (MarkedArrays.profileFunctor_surjective v H) F h

lemma reflects (h : ∀ ⦃x y : ActiveCat (MarkedContext v H)⦄ (f : x ⟶ y), MarkedArrays.W v H f →
      DGCat.DKEquivalence (((restrict v H).obj F).activeCat.map f)) :
    UniqueNullaryExtension.DetectsComparisons ((restrict v H).obj F).named
      (MarkedArrays.W v H) where
  inert := MarkedArrays.W_inert
  fullyFaithful hp hq e w :=
    ((MarkedDG.Q_dk _).2 (h _ (MarkedArrays.W_proj hp hq e w))).qff

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode
  CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh
variable {F G : SpatialAlgebra.Diagram (Rectangles H)} {A : BarAlgebra v}

section
variable {J : Type} [SmallCategory J] [HasProjections J] {X Y : SplitDiagram J MarkedDG}

private def tautologicalIso (X : SplitDiagram J MarkedDG) :
    X ≅ (DiagramLabelling.canonical X).induced :=
  have := (DiagramLabelling.strictLabels_canonical X).embed_iso (fun _ => Function.bijective_id)
  (asIso (DiagramLabelling.strictLabels_canonical X).embed).symm

@[reassoc]
private lemma tautologicalIso_natural (f : X ⟶ Y) :
    (tautologicalIso X).hom ≫ (DiagramLabelling.canonicalMap f).induced = f ≫
      (tautologicalIso Y).hom := by
  rw [← cancel_mono (tautologicalIso Y).inv, assoc, assoc, Iso.hom_inv_id, comp_id,
    ← cancel_epi (tautologicalIso X).inv, Iso.inv_hom_id_assoc]
  exact (DiagramLabelling.canonicalMap f).induced_embed (fun _ _ => rfl)
    (DiagramLabelling.strictLabels_canonical X) (DiagramLabelling.strictLabels_canonical Y)

end

abbrev Ambient (v : ArrayAction) (H : Decoration) :=
  restrict v H ⋙ SplitDiagram.name _

abbrev Reflects (v : ArrayAction) (F : SpatialAlgebra.Diagram (Rectangles H)) :=
  UniqueNullaryExtension.DetectsComparisons ((Ambient v H).obj F) (MarkedArrays.W v H)

private abbrev Labeling (A : BarAlgebra v) (F : SpatialAlgebra.Diagram (Rectangles H)) :=
  DiagramLabelling ((Ambient v H).obj F) (labels (barDiagram A H).splitDiagram)

abbrev Aligned (A : BarAlgebra v) (F : SpatialAlgebra.Diagram (Rectangles H)) :=
  LabelledComparison ((Ambient v H).obj F) (barDiagram A H).splitDiagram

variable (h : Reflects v F) (k : Reflects v G)

include h

private def labelingMap (s : Labeling A F) :
    (DiagramLabelling.canonical ((algebraDiagram v H).obj F)).Hom s (namedInclusion v F)
      (labelComparison A F) :=
  (Classical.choice ((unique_extension v F).labellingHom_unique h _ _ _ _)).default

private instance (s : Labeling A F) : IsIso (labelingMap h s).induced :=
  (labelingMap h s).induced_iso (fullyFaithful_namedInclusion F) (labelComparison_bij A F)

private def labelingIso (s : Labeling A F) : (algebraDiagram v H).obj F ≅ s.induced :=
  tautologicalIso _ ≪≫ asIso (labelingMap h s).induced

private lemma labelsEssSurj (s : Labeling A F) : s.EssentiallySurjective ↔ LabelsEssSurj F := by
  rw [← dk_namedInclusion_iff v F]
  refine ⟨fun r x => ?_, fun d => (labelingMap h s).essentiallySurjective d
      (DiagramLabelling.essentiallySurjective_canonical _)⟩
  have := LabelledComparison.iso_app (f := (labelingMap h s).induced) x
  exact ((labelingMap h s).induced_dk (DiagramLabelling.essentiallySurjective_canonical _) r x).mp
    (MarkedDG.dk_of_iso _)

include k

private lemma hom_unique (s : Labeling A F) (t : Labeling A G) (f : F ⟶ G) :
    Nonempty (Unique (s.Hom t ((Ambient v H).map f) (𝟙 _))) := by
  let b :=
    (labelingMap h s).pre_bij (w := t) (f' := (Ambient v H).map f) (labelComparison_bij A F) rfl

    (comp_id _)
  let U := Classical.choice ((unique_extension v F).labellingHom_unique k
    (DiagramLabelling.canonical _) t (namedInclusion v F ≫ (Ambient v H).map f) (labelComparison A F))
  obtain ⟨q, e⟩ := b.2 U.default
  exact ⟨⟨⟨q⟩, fun _ => b.1 ((U.uniq _).trans e.symm)⟩⟩

private lemma labelingIso_natural {s : Labeling A F} {t : Labeling A G} (f : F ⟶ G)
    (g : s.Hom t ((Ambient v H).map f) (𝟙 _)) :
    (labelingIso h s).hom ≫ g.induced = (algebraDiagram v H).map f ≫ (labelingIso k t).hom := by
  let := Classical.choice ((unique_extension v F).labellingHom_unique k
    (DiagramLabelling.canonical _) t (namedInclusion v F ≫ (Ambient v H).map f) (labelComparison A F))
  have e : (labelingMap h s).join g rfl (comp_id _) =
      (DiagramLabelling.canonicalMap ((algebraDiagram v H).map f)).join (labelingMap k t)
        (namedInclusion_natural v f) (labelComparison_unique A F _) :=
    Subsingleton.elim _ _
  apply congrArg DiagramLabelling.Hom.induced at e
  rw [DiagramLabelling.Hom.induced_join, DiagramLabelling.Hom.induced_join] at e
  unfold labelingIso
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, assoc, e, tautologicalIso_natural_assoc]

omit k

/-- Trace an alignment to a raw link. -/
def raw (a : Aligned A F) : DiagramIso A F :=
  a.isoToInduced ≪≫ (labelingIso h a.labelling).symm

private lemma raw_labelingIso (a : Aligned A F) :
    (raw h a).hom ≫ (labelingIso h a.labelling).hom = a.isoToInduced.hom := by
  rw [raw, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]

lemma isLocal (a : Aligned A F) (u : PrismLocal F) : IsLocal F where
  labelsEssSurj := (labelsEssSurj h a.labelling).mp a.essentiallySurjective
  prismLocal := u
  segal := by
    apply segal_of_restrict (v := v)
    intro x y z f g c
    have := (strong A H).splitDiagram_split c
    exact (MarkedDG.Q_dk _).mp ((a.dk_split_iff c).mpr (MarkedDG.dk_of_iso _))

lemma raw_surjective (p : LabelsEssSurj F) (l : DiagramIso A F) :
    ∃ a, raw h a = l := by
  let s : Labeling A F :=
    (DiagramLabelling.canonical (barDiagram A H).splitDiagram).push (l.hom ≫ namedInclusion v F)
  have «over» (f : (barDiagram A H).splitDiagram ⟶ s.induced) :
      ∀ x z, (f.app x).obj z = z := by
    rw [LabelledComparison.fixesLabels_iff,
      ← cancel_epi (labelComparison A F), comp_id]
    exact labelComparison_unique A F _
  let a : Aligned A F := ⟨s, (labelsEssSurj h s).mpr p, l ≪≫ labelingIso h s, «over» _⟩
  refine ⟨a, Iso.ext ?_⟩
  exact (cancel_mono (labelingIso h a.labelling).hom).mp (raw_labelingIso h a)

include k

lemma raw_hom_unique (a : Aligned A F) (b : Aligned A G) (f : F ⟶ G) :
    Subsingleton (a.Hom b ((Ambient v H).map f)) := by

  obtain ⟨u⟩ := hom_unique h k a.labelling b.labelling f
  exact ⟨fun _ _ => LabelledComparison.Hom.ext (Subsingleton.elim ..)⟩

lemma raw_hom (a : Aligned A F) (b : Aligned A G) (f : F ⟶ G) :
    Nonempty (a.Hom b ((Ambient v H).map f)) ↔
      (raw h a).hom ≫ (algebraDiagram v H).map f = (raw k b).hom := by
  obtain ⟨u⟩ := hom_unique h k a.labelling b.labelling f
  have iff (g : a.labelling.Hom b.labelling ((Ambient v H).map f) (𝟙 _)) :
      (raw h a).hom ≫ (algebraDiagram v H).map f = (raw k b).hom ↔
        a.isoToInduced.hom ≫ g.induced = b.isoToInduced.hom := by
    rw [← cancel_mono (labelingIso k b.labelling).hom, raw_labelingIso, assoc,
      ← labelingIso_natural h k f g, ← assoc, raw_labelingIso]
  exact ⟨fun ⟨j⟩ => (iff j.labelling).mpr j.square,
    fun e => ⟨⟨_, (iff u.default).mp e⟩⟩⟩

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! ## Match `Solutions` to aligned local shows -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

attribute [local instance] DGCat.relativeDK
open CylinderMovie

abbrev InvertsSteps (H : Decoration) :
    ObjectProperty (SpatialAlgebra.Diagram (Rectangles H)) := PrismLocal

lemma invertsSteps_iff (F : SpatialAlgebra.Diagram (Rectangles H)) :
    InvertsSteps H F ↔ Grothendieck.ActiveLocal F.activeCat :=
  ⟨fun s _ _ f x => s ⟨_, x⟩ f.unop, fun s x _ f => s f.op x.fiber⟩

lemma invertsSteps_reflects (v : ArrayAction) (x : FullSubcat (InvertsSteps H)) :
    Reflects v x.val :=
  reflects (fun _ _ f h => ((invertsSteps_iff x.val).mp x.prop).cocart
      (f := (MarkedArrays.profileStructure v H).map f)
    ((Grothendieck.activeCatCocart_iff _ ((MarkedArrays.profileStructure v H).map f)).mpr (MarkedArrays.W_fiber h)))

abbrev AlignedLifts (A : BarAlgebra v) (H : Decoration) :=
  ((strictLiftFamily (barDiagram A H).splitDiagram).pull
    (FullSubcat.forget (InvertsSteps H) ⋙ restrict v H)).Total

variable {A : BarAlgebra v}

private abbrev align (x : AlignedLifts A H) : Aligned A x.base.val := x.val

private lemma isLocal_alignedLifts (x : AlignedLifts A H) : IsLocal x.base.val :=
  isLocal (invertsSteps_reflects v x.base) (align x) x.base.prop

variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {T : TestBars} {X : TracedAlgebra v o}
  (p : MarkedArrays.CouponCriterion v .plain) (r : Recognizable T X)

private abbrev colorDiagramIso (x : AlignedLifts A H) : DiagramIso A x.base.val :=
  raw (invertsSteps_reflects v x.base) (align x)

variable (X) in
private def history (x : AlignedLifts X.image H) :=
  (matches_history p X (isLocal_alignedLifts x) (colorDiagramIso x)).choose

private lemma matchesAlignedLifts (x : AlignedLifts X.image H) :
    Matches X (isLocal_alignedLifts x) (colorDiagramIso x) (history X p x) :=
  (matches_history p X (isLocal_alignedLifts x) (colorDiagramIso x)).choose_spec

include r in
private lemma kept (x y : AlignedLifts X.image H) (f : x.base.val ⟶ y.base.val) :
    (history X p x).PreservedBy (history X p y) f ↔
      Nonempty ((align x).Hom (align y) ((Comparison.Ambient v H).map f)) :=
  ((matchesAlignedLifts p x).kept r (matchesAlignedLifts p y) f).trans (raw_hom _ _ _ _ _).symm

variable (H)

def record (r : Recognizable T X) :
    AlignedLifts X.image H ⥤ (decoratedCriterion H T X).Solutions where
  obj x := ⟨⟨x.base.val, isLocal_alignedLifts x⟩, history X p x, (matchesAlignedLifts p x).allowed T⟩
  map {x y} f := ⟨⟨f.base.val, f.base.prop⟩, ⟨(kept p r x y f.base.val).mpr ⟨f.val⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (record H p r).Faithful where
  map_injective {x y} a b e := by
    have d : a.base = b.base := FullSubcat.hom_ext (congrArg (fun g => g.base.val) e)
    obtain ⟨c, hc⟩ := Displayed.exists_overHom a d
    have u := raw_hom_unique (invertsSteps_reflects v x.base) (invertsSteps_reflects v y.base)
      (align x) (align y) b.base.val
    exact hc.symm.trans (Displayed.arrow_inj.mpr (u.allEq c b.val))

instance : (record H p r).Full where
  map_surjective {x y} f := by
    obtain ⟨a⟩ := (kept p r x y f.base.val).mp f.val.down
    exact ⟨⟨⟨f.base.val, f.base.prop⟩, a⟩, rfl⟩

private lemma surj : Function.Surjective (record H p r).obj := by
  rintro ⟨⟨F, s⟩, E, w⟩
  obtain ⟨l, m⟩ := matches_diagramIso r w
  let y : FullSubcat (InvertsSteps H) := ⟨F, s.prismLocal⟩
  obtain ⟨a, e⟩ := raw_surjective (invertsSteps_reflects v y) s.labelsEssSurj l
  let x : AlignedLifts X.image H := ⟨y, a⟩
  have k : Matches X s (colorDiagramIso x) E := by rw [show colorDiagramIso x = l from e]; exact m
  have h : E = history X p x := k.unique (matchesAlignedLifts p x)
  subst E
  exact ⟨x, rfl⟩

instance : (record H p r).EssSurj where
  mem_essImage b := by
    obtain ⟨x, rfl⟩ := surj H p r b
    exact ⟨x, ⟨Iso.refl _⟩⟩

instance : (record H p r).IsEquivalence :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end

end OAI.Geometry.Skein.CouponArray.Comparison
