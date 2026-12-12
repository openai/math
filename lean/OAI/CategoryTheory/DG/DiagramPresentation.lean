import OAI.CategoryTheory.DG.DKPresentation
import OAI.CategoryTheory.DG.LabelledComparison
import OAI.CategoryTheory.DG.SectionLabels
import OAI.CategoryTheory.DG.SplitColimits

/-!
Presentations of marked diagrams correspond to diagrams of DK presentations. Normalizing the labels
gives a strict lift.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

structure DiagramPresentation (P : SplitDiagram J MarkedDG) where
  base : SplitDiagram J DG.DGCat
  label : SplitDiagram J Type
  labelling : DiagramLabelling base.named label
  essentiallySurjective : labelling.EssentiallySurjective
  isoToInduced : P ≅ labelling.induced

namespace DiagramPresentation
variable {P Q : SplitDiagram J MarkedDG} {x y z : DiagramPresentation P}

structure Hom (x y : DiagramPresentation P) where
  base : x.base ⟶ y.base
  label : x.label ⟶ y.label
  labelling : x.labelling.Hom y.labelling base.named label
  square : x.isoToInduced.hom ≫ labelling.induced = y.isoToInduced.hom

namespace Hom

lemma ext {f g : Hom x y}
    (e : f.base = g.base)
    (s : f.labelling.total = g.labelling.total) : f = g := by
  have l : f.label = g.label := congrArg (DiagramLabelling.label J).map s
  obtain ⟨a, b, u, h⟩ := f
  obtain ⟨c, d, v, k⟩ := g
  change a = c at e
  change b = d at l
  subst c d
  obtain rfl : u = v := DiagramLabelling.Hom.total_ext s
  rfl

def id (x : DiagramPresentation P) : Hom x x :=
  ⟨𝟙 _, 𝟙 _, x.labelling.id, by rw [DiagramLabelling.induced_id, comp_id]⟩

private lemma eq (f : Hom x y) (g : Hom y z) :
    f.base.named ≫ g.base.named = (f.base ≫ g.base).named :=
  ((SplitDiagram.name J).map_comp _ _).symm

def comp (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.base ≫ g.base, f.label ≫ g.label,
    f.labelling.join g.labelling (eq f g) rfl, by
      unfold DiagramLabelling.Hom.join
      rw [DiagramLabelling.Hom.induced_cast, DiagramLabelling.Hom.induced_comp, ← assoc, f.square, g.square]⟩

lemma total_id (x : DiagramPresentation P) :
    (id x).labelling.total = 𝟙 _ := rfl

lemma total_comp (f : Hom x y) (g : Hom y z) :
    (comp f g).labelling.total = f.labelling.total ≫ g.labelling.total :=
  f.labelling.total_join g.labelling (eq f g) rfl

end Hom

instance : Category.{0} (DiagramPresentation P) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (id_comp _) (by rw [Hom.total_comp, Hom.total_id, id_comp])
  comp_id f := Hom.ext (comp_id _) (by rw [Hom.total_comp, Hom.total_id, comp_id])
  assoc f g h := Hom.ext (assoc ..) (by simp only [Hom.total_comp, assoc])

lemma total_comp (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).labelling.total = f.labelling.total ≫ g.labelling.total :=
  f.total_comp g

instance (f : x ⟶ y) : IsIso f.labelling.induced :=
  IsIso.of_isIso_fac_left f.square

lemma iso_label (f : x ⟶ y) : IsIso f.label :=
  inferInstanceAs (IsIso ((DiagramLabelling.labels J).map f.labelling.induced))

def labelIso (x : DiagramPresentation P) : (DiagramLabelling.labels J).obj P ≅ x.label :=
  (DiagramLabelling.labels J).mapIso x.isoToInduced

lemma labelIso_square (f : x ⟶ y) :
    x.labelIso.hom ≫ f.label = y.labelIso.hom :=
  congrArg (DiagramLabelling.labels J).map f.square

lemma label_eq (f g : x ⟶ y) : f.label = g.label :=
  (cancel_epi x.labelIso.hom).mp ((labelIso_square f).trans (labelIso_square g).symm)

lemma arrowUnit_ext {f g : x ⟶ y}
    (b : f.base = g.base)
    (t : ∀ i z, f.labelling.arrowUnit i z = g.labelling.arrowUnit i z) :
    f = g :=
  Hom.ext b <| SplitDiagram.Hom.ext <| funext fun i =>
    LabelledDG.hom_ext (congrArg (fun h => h.named.app i) b)
      (congrArg (fun k => k.app i) (label_eq f g)) (t i)

lemma dk (f : x ⟶ y) (i : J) : MarkedDG.DKEquivalence (f.base.named.app i) := by
  have := LabelledComparison.iso_app (f := f.labelling.induced) i
  exact (f.labelling.induced_dk x.essentiallySurjective y.essentiallySurjective i).mp
    (MarkedDG.dk_of_iso _)

lemma factor (g : y ⟶ z) (h : x ⟶ z) (a : x.base ⟶ y.base)
    (e : a ≫ g.base = h.base) :
    ∃ f : x ⟶ y, f.base = a ∧ f ≫ g = h := by
  have := iso_label g
  let b := h.label ≫ CategoryTheory.inv g.label
  have d : b ≫ g.label = h.label := by simp [b]
  have e' : a.named ≫ g.base.named = h.base.named :=
    ((SplitDiagram.name J).map_comp _ _).symm.trans (congrArg _ e)
  obtain ⟨s, hs⟩ := (g.labelling.factors_cart (fun i => (dk g i).qff) e' d h.labelling).exists
  have eq : s.induced ≫ g.labelling.induced = h.labelling.induced :=
    ((LabelledDG.inducedFunctor J).map_comp _ _).symm.trans (congrArg _ hs)
  have w : x.isoToInduced.hom ≫ s.induced = y.isoToInduced.hom := by
    rw [← cancel_mono g.labelling.induced, assoc, eq, h.square, g.square]
  exact ⟨⟨a, b, s, w⟩, rfl, Hom.ext e ((total_comp _ g).trans hs)⟩

lemma iso (f : x ⟶ y) (i : IsIso f.base) : IsIso f := by
  obtain ⟨g, gb, e⟩ := factor f (𝟙 y) _ (IsIso.inv_hom_id f.base)
  obtain ⟨u, _, d⟩ := factor g (𝟙 x) f.base (by rw [gb]; exact IsIso.hom_inv_id _)
  have : u = f := by simpa only [assoc,e,comp_id,id_comp] using congrArg (· ≫ f) d
  subst u
  exact ⟨g, d, e⟩

def shift (i : Q ≅ P) : DiagramPresentation P ⥤ DiagramPresentation Q where
  obj x := { x with isoToInduced := i ≪≫ x.isoToInduced }
  map f := ⟨f.base, f.label, f.labelling, by
    rw [Iso.trans_hom, Iso.trans_hom, assoc, f.square]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (i : Q ≅ P) : (shift i).Faithful where
  map_injective {_ _ _ _} e :=
    Hom.ext (congrArg (fun h => h.base) e) (congrArg (fun h => h.labelling.total) e)

instance (i : Q ≅ P) : (shift i).Full where
  map_surjective {x y} f := ⟨⟨f.base, f.label, f.labelling, by
    rw [← cancel_epi i.hom, ← assoc]
    exact f.square⟩, rfl⟩

lemma shift_unshift (i : Q ≅ P) (x : DiagramPresentation Q) :
    (shift i).obj ((shift i.symm).obj x) = x :=
  congrArg (fun j => { x with isoToInduced := j }) (i.self_symm_id_assoc x.isoToInduced)

instance (i : Q ≅ P) : (shift i).IsEquivalence where
  essSurj := ⟨fun x => ⟨_, ⟨eqToIso (shift_unshift i x)⟩⟩⟩

variable {K : Type} [SmallCategory K] [HasProjections K]
    {F : K ⥤ J} (h : PreservesCuts F)

def pullObj (x : DiagramPresentation P) : DiagramPresentation ((h.pull MarkedDG).obj P) where
  base := (h.pull DG.DGCat).obj x.base
  label := (h.pull Type).obj x.label
  labelling := x.labelling.restrict h
  essentiallySurjective := x.essentiallySurjective.restrict h
  isoToInduced := (h.pull MarkedDG).mapIso x.isoToInduced

def pullHom (f : x ⟶ y) : pullObj h x ⟶ pullObj h y where
  base := (h.pull DG.DGCat).map f.base
  label := (h.pull Type).map f.label
  labelling := f.labelling.restrict h
  square := SplitDiagram.Hom.ext <| funext fun i => congrArg (fun a => a.app (F.obj i)) f.square

def pull (P : SplitDiagram J MarkedDG) :
    DiagramPresentation P ⥤ DiagramPresentation ((h.pull MarkedDG).obj P) where
  obj := pullObj h
  map := pullHom h
  map_id _ := arrowUnit_ext rfl (fun _ _ => rfl)
  map_comp _ _ := arrowUnit_ext rfl (fun _ _ => rfl)

end DiagramPresentation

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace DiagramPresentation
variable {P Q : SplitDiagram J MarkedDG} {x y z : DiagramPresentation P}

def ofStrictLift (x : StrictLifts P) : DiagramPresentation P where
  base := x.base
  label := (DiagramLabelling.labels J).obj P
  labelling := x.alignment.labelling
  essentiallySurjective := x.alignment.essentiallySurjective
  isoToInduced := x.alignment.isoToInduced

def includeStrictLifts (P : SplitDiagram J MarkedDG) : StrictLifts P ⥤ DiagramPresentation P where
  obj := ofStrictLift
  map f := ⟨f.base, 𝟙 _, (StrictLifts.under f).labelling, (StrictLifts.under f).square⟩
  map_id _ := arrowUnit_ext rfl (fun _ _ => rfl)
  map_comp _ _ := arrowUnit_ext rfl (fun _ _ => rfl)

private lemma labelIso_apply (x : StrictLifts P) (i : J) (z) :
    ((ofStrictLift x).labelIso.hom.app i) z = z :=
  x.alignment.fixesLabels i z

lemma label_id {x y : StrictLifts P} (f : ofStrictLift x ⟶ ofStrictLift y) :
    f.label = 𝟙 _ :=
  SplitDiagram.Hom.ext <| funext fun i => ConcreteCategory.hom_ext _ _ fun z =>
    calc
      _ = (f.label.app i) (((ofStrictLift x).labelIso.hom.app i) z) :=
        congrArg _ (labelIso_apply x i z).symm
      _ = _ := (congrArg (fun a => a.app i z) (labelIso_square f)).trans (labelIso_apply y i z)

instance : (includeStrictLifts P).Full where
  map_surjective {x y} f :=
    ⟨⟨f.base, f.labelling.cast rfl (label_id f), by rw [DiagramLabelling.Hom.induced_cast]; exact f.square⟩,
      arrowUnit_ext rfl (fun _ _ => rfl)⟩

lemma strictLifts_ext {x y : StrictLifts P} {f g : x ⟶ y}
    (h : f.base = g.base)
    (k : (StrictLifts.under f).labelling.total = (StrictLifts.under g).labelling.total) :
    f = g := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g
  change a = c at h
  subst c
  have : b = d := LabelledComparison.Hom.total_ext k
  subst d
  rfl

instance : (includeStrictLifts P).Faithful where
  map_injective e := strictLifts_ext
    (congrArg (fun f => f.base) e)
    (congrArg (fun f => f.labelling.total) e)

variable (x)

def normalized : DiagramLabelling x.base.named ((DiagramLabelling.labels J).obj P) :=
  x.labelling.reindex x.labelIso.hom

def arrow : x.normalized.Hom x.labelling (𝟙 _) x.labelIso.hom :=
  x.labelling.fromReindex _

lemma bij (i : J) : Function.Bijective (x.labelIso.hom.app i) :=
  (((SplitDiagram.forget J Type).mapIso x.labelIso).app ⟨i⟩).toEquiv.bijective

instance : IsIso x.arrow.induced :=
  x.arrow.induced_iso (DiagramLabelling.qff_id _) x.bij

private lemma over (f : P ⟶ x.normalized.induced)
    (e : f ≫ x.arrow.induced = x.isoToInduced.hom) (i : J) (z) :
    (f.app i).obj z = z :=
  (x.bij i).injective (congrArg (fun a => (a.app i).obj z) e)

def toStrictLift : StrictLifts P :=
  ⟨x.base, {
    labelling := x.normalized
    essentiallySurjective := x.arrow.essentiallySurjective_left (DiagramLabelling.qff_id _)
      (fun i => (x.bij i).surjective) x.essentiallySurjective
    isoToInduced := x.isoToInduced ≪≫ (asIso x.arrow.induced).symm
    fixesLabels := x.over _ (by simp)
  }⟩

def counit : ofStrictLift x.toStrictLift ⟶ x :=
  ⟨𝟙 _, x.labelIso.hom, x.arrow, by
    change (x.isoToInduced ≪≫ (asIso x.arrow.induced).symm).hom ≫ x.arrow.induced = _
    simp⟩

instance : IsIso (counit x) :=
  iso _ (inferInstanceAs (IsIso (𝟙 x.base)))

instance : (includeStrictLifts P).IsEquivalence where
  essSurj := ⟨fun x => ⟨x.toStrictLift, ⟨asIso x.counit⟩⟩⟩

end DiagramPresentation

end

end OAI.CategoryTheory.DG

/-! ## `DiagramPresentation` transport -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace DiagramPresentation

variable {J : Type} [SmallCategory J] [HasProjections J]
  {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J}
  {P : SplitDiagram J MarkedDG}

lemma include_pull (h : PreservesCuts F) (P : SplitDiagram J MarkedDG) :
    includeStrictLifts P ⋙ pull h P = StrictLifts.restrict h P ⋙ includeStrictLifts _ :=
  rfl

lemma zigzagEquivalence (h : PreservesCuts F) (w : ZigzagEquivalence (StrictLifts.restrict h P)) :
    ZigzagEquivalence (pull h P) := by
  apply (ZigzagEquivalence.equivalence (includeStrictLifts P)).right_iff.mp
  rw [include_pull]
  exact w.comp (ZigzagEquivalence.equivalence _)

attribute [local instance] DGCat.relativeDK

lemma segal (x : DiagramPresentation P) (g : P.Strong) : x.base.Segal := by
  intro _ _ _ _ _ c
  have := g c
  exact (StrictLifts.dk_split_iff x.toStrictLift c).mpr (MarkedDG.dk_of_iso _)

lemma forward (x : DiagramPresentation P) {Y : SplitDiagram J DG.DGCat} (f : x.base ⟶ Y)
    (w : ∀ t, WeakEq (f.app t)) :
    ∃ y : DiagramPresentation P, y.base = Y ∧ Zigzag x y := by
  obtain ⟨b, ⟨u⟩⟩ := LabelledComparison.src f.named
    (fun t => (SplitDiagram.named_weakEq f t).mpr (w t)) x.toStrictLift.alignment
  exact ⟨ofStrictLift ⟨Y, b⟩, rfl, (Zigzag.of_inv x.counit).trans
    (.of_hom ((includeStrictLifts P).map ⟨f, u⟩))⟩

lemma backward (x : DiagramPresentation P) {Y : SplitDiagram J DG.DGCat} (f : Y ⟶ x.base)
    (w : ∀ t, WeakEq (f.app t)) :
    ∃ y : DiagramPresentation P, y.base = Y ∧ Zigzag x y := by
  obtain ⟨b, ⟨u⟩⟩ := LabelledComparison.tgt f.named
    (fun t => (SplitDiagram.named_weakEq f t).mpr (w t)) x.toStrictLift.alignment
  exact ⟨ofStrictLift ⟨Y, b⟩, rfl, (Zigzag.of_inv x.counit).trans
    (.of_inv ((includeStrictLifts P).map ⟨f, u⟩))⟩

end DiagramPresentation

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace DKPresentation
variable {J : Type} [SmallCategory J] [HasProjections J]
variable {P Q : SplitDiagram J DKPresentation}

def strictDiagram (P : SplitDiagram J DKPresentation) : SplitDiagram J DG.DGCat where
  obj x := (P.obj x).strict
  map h := (P.map h).strict
  unit h := strictFunctor.mapIso (P.unit h)
  split c := (P.split c).strict
  map_id x := congrArg Hom.strict (P.map_id x)
  map_comp h k := congrArg Hom.strict (P.map_comp h k)
  unit_natural h a b := congrArg Hom.strict (P.unit_natural h a b)
  natural c d f l r p q := congrArg Hom.strict (P.natural c d f l r p q)
  flip c := congrArg Hom.strict (P.flip c)
  cons c e h := congrArg Hom.strict (P.cons c e h)
  coassoc d e f g p q r := congrArg Hom.strict (P.coassoc d e f g p q r)

def strictDiagramMap (f : P ⟶ Q) : strictDiagram P ⟶ strictDiagram Q where
  app x := (f.app x).strict
  natural h := congrArg Hom.strict (f.natural h)
  split c := congrArg Hom.strict (f.split c)
  unit h := congrArg Hom.strict (f.unit h)

private lemma presentsSplit {X Y Z : DKPresentation} (f : X ⟶ Y ⊗ Z) :
    PresentsHom f (f.labelled : X.labelled ⟶ Y.labelled ⊗ Z.labelled) :=
  presentsHom f

private lemma presentsUnitHom {X : DKPresentation} (f : X ⟶ 𝟙_ DKPresentation) :
    PresentsHom f (f.labelled : X.labelled ⟶ 𝟙_ LabelledDG) :=
  presentsHom f

def labelledDiagram (P : SplitDiagram J DKPresentation) : SplitDiagram J LabelledDG where
  obj x := (P.obj x).labelled
  map h := (P.map h).labelled
  unit h := labelsFunctor.mapIso (P.unit h)
  split c := (P.split c).labelled
  map_id x := (presentsHom _).transfer (presentsObj _).id (P.map_id x)
  map_comp h k := (presentsHom _).transfer ((presentsHom _).comp (presentsHom _)) (P.map_comp h k)
  unit_natural h a b :=
    ((presentsHom _).comp (presentsUnitHom _)).transfer (presentsUnitHom _) (P.unit_natural h a b)
  natural c d f l r p q :=
    ((presentsHom _).comp (presentsSplit _)).transfer
      ((presentsSplit _).comp ((presentsHom _).tensor (presentsHom _))) (P.natural c d f l r p q)
  flip c :=
    (presentsSplit _).transfer ((presentsSplit _).comp ((presentsObj _).swap (presentsObj _))) (P.flip c)
  cons c e h :=
    ((presentsSplit _).comp ((presentsUnitHom _).right (presentsObj _))).transfer (presentsObj _).left' (P.cons c e h)
  coassoc d e f g p q r :=
    ((presentsSplit _).comp (((presentsSplit _).right (presentsObj _)).comp
      ((presentsObj _).assoc (presentsObj _) (presentsObj _)))).transfer
    ((presentsSplit _).comp ((presentsObj _).whisker (presentsSplit _))) (P.coassoc d e f g p q r)

def labelledDiagramMap (f : P ⟶ Q) : labelledDiagram P ⟶ labelledDiagram Q where
  app x := (f.app x).labelled
  natural h := ((presentsHom _).comp (presentsHom _)).transfer ((presentsHom _).comp (presentsHom _)) (f.natural h)
  split c := ((presentsHom _).comp (presentsSplit _)).transfer
    ((presentsSplit _).comp ((presentsHom _).tensor (presentsHom _))) (f.split c)
  unit h := ((presentsHom _).comp (presentsUnitHom _)).transfer (presentsUnitHom _) (f.unit h)

def labelDiagram (P : SplitDiagram J DKPresentation) : SplitDiagram J Type :=
  (DiagramLabelling.label J).obj (labelledDiagram P)

def labelDiagramMap (f : P ⟶ Q) : labelDiagram P ⟶ labelDiagram Q :=
  (DiagramLabelling.label J).map (labelledDiagramMap f)

def labelling (P : SplitDiagram J DKPresentation) :
    DiagramLabelling (strictDiagram P).named (labelDiagram P) :=
  DiagramLabelling.pack (labelledDiagram P)

def labellingMap (f : P ⟶ Q) :
    (labelling P).Hom (labelling Q) (strictDiagramMap f).named (labelDiagramMap f) :=
  DiagramLabelling.packHom (labelledDiagramMap f)

lemma essentiallySurjective (P : SplitDiagram J DKPresentation) :
    (labelling P).EssentiallySurjective :=
  fun x => (P.obj x).dk.cover

end DKPresentation

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {P Q : SplitDiagram J DKPresentation}
open LabelledDG LabelledDG.FullModel

def DKPresentation.inducedIso (X : DKPresentation) : X.marked ≅ X.labelled.sub :=
  X.fullModel.arrowIso X.labelled.fullModel (Iso.refl _)

lemma DKPresentation.read_inducedIso (X : DKPresentation) :
    X.fullModel.IsInduced X.labelled.fullModel (𝟙 _) (inducedIso X).hom :=
  X.fullModel.isInduced X.labelled.fullModel _

lemma DKPresentation.square {X Y : DKPresentation} (f : X ⟶ Y) :
    f.marked ≫ (inducedIso Y).hom =
      (inducedIso X).hom ≫ X.labelled.fullModel.arrow Y.labelled.fullModel f.labelled :=
  (f.read.comp (read_inducedIso _)).transfer ((read_inducedIso _).comp (isInduced ..))
    ((comp_id _).trans (id_comp _).symm)

lemma DKPresentation.unit_square {X : DKPresentation} (f : X ⟶ 𝟙_ DKPresentation) :
    (inducedIso X).hom ≫ X.labelled.fullModel.arrow .unit f.labelled = f.marked ≫ 𝟙 _ :=
  ((read_inducedIso _).comp (isInduced ..)).transfer (f.read.comp (FullModel.id _))
    ((id_comp _).trans (comp_id _).symm)

lemma DKPresentation.split_square {X Y Z : DKPresentation} (f : X ⟶ Y ⊗ Z) :
    (inducedIso X).hom ≫ X.labelled.fullModel.arrow (Y.labelled.fullModel.tensor
        Z.labelled.fullModel) f.labelled =
      (f.marked ≫ 𝟙 _) ≫ ((inducedIso Y).hom ⊗ₘ (inducedIso Z).hom) := by
  rw [comp_id]
  refine ((read_inducedIso _).comp (isInduced ..)).transfer
    (f.read.comp ((read_inducedIso _).tensor (read_inducedIso _))) ?_
  rw [id_tensorHom_id, id_comp]
  exact (comp_id _).symm

def DKPresentation.inMap (P : SplitDiagram J DKPresentation) :
    P.postObj markedFunctor ⟶ (labelling P).induced where
  app x := (inducedIso (P.obj x)).hom
  natural h := square (P.map h)
  unit h := unit_square (P.unit h).hom
  split c := split_square (P.split c)

instance (P : SplitDiagram J DKPresentation) : IsIso (DKPresentation.inMap P) :=
  SplitDiagram.iso_of_app _ fun x => inferInstanceAs (IsIso (DKPresentation.inducedIso (P.obj x)).hom)

lemma DKPresentation.in_natural (f : P ⟶ Q) :
    (SplitDiagram.post J markedFunctor).map f ≫ inMap Q = inMap P ≫ (labellingMap f).induced :=
  SplitDiagram.Hom.ext <| funext fun x => square (f.app x)

variable {B : SplitDiagram J MarkedDG}

def DKPresentation.decode (b : B ⟶ P.postObj markedFunctor) (h : IsIso b) :
    DiagramPresentation B where
  base := strictDiagram P
  label := labelDiagram P
  labelling := labelling P
  essentiallySurjective := essentiallySurjective P
  isoToInduced := asIso (b ≫ inMap P)

def DKPresentation.decodeMap {b : B ⟶ P.postObj markedFunctor} {c : B ⟶ Q.postObj markedFunctor}
    (h : IsIso b) (k : IsIso c)
    (f : P ⟶ Q) (w : b ≫ (SplitDiagram.post J markedFunctor).map f = c) :
    decode b h ⟶ decode c k where
  base := strictDiagramMap f
  label := labelDiagramMap f
  labelling := labellingMap f
  square := by
    change (b ≫ inMap P) ≫ (labellingMap f).induced = c ≫ inMap Q
    rw [Category.assoc, ← in_natural, ← Category.assoc, w]

lemma DiagramPresentation.same {B : SplitDiagram J MarkedDG}
    (x : DiagramPresentation B) {m : B ≅ x.labelling.induced} (e : x.isoToInduced.hom = m.hom) :
    x = {x with isoToInduced := m} :=
  congrArg (fun l => {x with isoToInduced := l}) (Iso.ext e)

variable {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J} (d : PreservesCuts F)

lemma DKPresentation.pull_decode (b : B ⟶ P.postObj markedFunctor) (h : IsIso b) :
    (DiagramPresentation.pull d B).obj (decode b h) =
      decode (P := (d.pull DKPresentation).obj P) ((d.pull MarkedDG).map b)
        (inferInstanceAs (IsIso ((d.pull MarkedDG).map b))) :=
  by
    apply DiagramPresentation.same
    exact SplitDiagram.Hom.ext <| funext fun _ => rfl

/-! ## Inverse construction -/

namespace DKPresentation.Assemble
variable (X : DiagramPresentation B)

def presentation (x : J) : DKPresentation :=
  ⟨X.labelling.induced.obj x, X.base.obj x, X.labelling.inc x, X.essentiallySurjective.dk_inc x⟩

lemma presents_obj (x : J) : PresentsObj (presentation X x) (X.labelling.total.obj x) := rfl

def map {x y : J} {f : x ⟶ y} (h : Active f) : presentation X x ⟶ presentation X y :=
  Hom.of (X.base.map h) (X.labelling.total.map h) rfl

def split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    presentation X x ⟶ presentation X a ⊗ presentation X b :=
  Hom.of (X.base.split c) (X.labelling.total.split c) rfl

def unit {x : J} (h : IsEmpty (Slot x)) :
    LiftIso (presentation X x) (𝟙_ DKPresentation) :=
  ⟨X.base.unit h, X.labelling.total.unit h, rfl, rfl⟩

lemma presents_map {x y : J} {f : x ⟶ y} (h : Active f) :
    PresentsHom (map X h) (X.labelling.total.map h) :=
  presentsHom _

lemma presents_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    PresentsHom (split X c) (X.labelling.total.split c) :=
  presentsHom _

lemma presents_unit {x : J} (h : IsEmpty (Slot x)) :
    PresentsHom (Assemble.unit X h).iso.hom (X.labelling.total.unit h).hom :=
  presentsHom _

end DKPresentation.Assemble

open DKPresentation.Assemble

def DKPresentation.encode (X : DiagramPresentation B) : SplitDiagram J DKPresentation where
  obj := presentation X
  map := map X
  split := split X
  unit h := (DKPresentation.Assemble.unit X h).iso
  map_id x := (presents_map X _).ext (presents_obj X _).id (X.base.map_id x) (X.labelling.total.map_id x)
  map_comp h k := (presents_map X _).ext ((presents_map X h).comp (presents_map X k))
    (X.base.map_comp h k) (X.labelling.total.map_comp h k)
  unit_natural h a b :=
    ((presents_map X h).comp (presents_unit X b)).ext (presents_unit X a)
      (X.base.unit_natural h a b) (X.labelling.total.unit_natural h a b)
  natural c d f l r p q :=
    ((presents_map X f).comp (presents_split X d)).ext ((presents_split X c).comp ((presents_map X l).tensor (presents_map X r)))
      (X.base.natural c d f l r p q) (X.labelling.total.natural c d f l r p q)
  flip c :=
    (presents_split X c.flip).ext ((presents_split X c).comp ((presents_obj X _).swap (presents_obj X _)))
      (X.base.flip c) (X.labelling.total.flip c)
  cons c e h :=
    ((presents_split X c).comp ((presents_unit X h).right (presents_obj X _))).ext (presents_obj X _).left'
      (X.base.cons c e h) (X.labelling.total.cons c e h)
  coassoc d e f g p q r :=
    ((presents_split X f).comp (((presents_split X d).right (presents_obj X _)).comp
      ((presents_obj X _).assoc (presents_obj X _) (presents_obj X _)))).ext
    ((presents_split X g).comp ((presents_obj X _).whisker (presents_split X e)))
      (X.base.coassoc d e f g p q r) (X.labelling.total.coassoc d e f g p q r)

private lemma DKPresentation.from_isoToInduced (P : SplitDiagram J DKPresentation)
    (i : B ≅ (labelling P).induced) :
    ∃ (b : B ⟶ P.postObj markedFunctor) (h : IsIso b),
      decode b h = (⟨strictDiagram P, labelDiagram P, labelling P, essentiallySurjective P, i⟩ :
          DiagramPresentation B) :=
  ⟨i.hom ≫ CategoryTheory.inv (inMap P), inferInstance,
    DiagramPresentation.same (decode (i.hom ≫ CategoryTheory.inv (inMap P)) (by infer_instance))
      (m := i) (by
      change (i.hom ≫ CategoryTheory.inv (inMap P)) ≫ inMap P = i.hom
      rw [Category.assoc, IsIso.inv_hom_id, comp_id])⟩

lemma DKPresentation.decode_encode (X : DiagramPresentation B) :
    ∃ (b : B ⟶ (encode X).postObj markedFunctor) (h : IsIso b),
      decode b h = X :=
  from_isoToInduced (encode X) X.isoToInduced

lemma DKPresentation.split_iso (b : B ⟶ P.postObj markedFunctor) (h : IsIso b)
    {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (l : IsIso (B.split c))
    (u : IsIso ((decode b h).base.split c)) :
    IsIso (P.split c) := by
  have (t : J) : IsIso (b.app t) := LabelledComparison.iso_app (f := b) t
  have f : IsIso ((P.postObj markedFunctor).split c) := IsIso.of_isIso_fac_left (b.split c)
  refine iso_of_iso _ u ?_
  change IsIso ((P.split c).marked ≫ 𝟙 _) at f
  rwa [comp_id] at f

end

end OAI.CategoryTheory.DG
