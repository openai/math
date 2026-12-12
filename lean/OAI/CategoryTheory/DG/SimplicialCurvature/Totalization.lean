import OAI.CategoryTheory.DG.SimplicialCurvature.Basic
import OAI.CategoryTheory.StrictBar.ReducedSubdiagram

/-!
The two face maps induce equal classes in totalization. Vertex classes describe the potential and
its behavior under rescaling.
-/

/-! In totalization, classes from two faces agree. -/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
open Simplicial Opposite SimplicialTotal SimplicialDGCat

local infixl:80 " ▸ᵂ " => MonoidalCategoryStruct.whiskerRight
local infixr:81 " ◂ᵂ " => MonoidalCategoryStruct.whiskerLeft

def liftZero (X : Cochain) : X ⟶ standardChains.obj ⦋0⦌ ⊗ X :=
  (λ_ _).inv ≫ inv (aug (Δstd.obj ⦋0⦌)) ▸ᵂ _

lemma lift_zero_natural {X Y : Cochain} (f : X ⟶ Y) :
    f ≫ liftZero Y = liftZero X ≫ standardChains.obj ⦋0⦌ ◂ᵂ f := by
  unfold liftZero
  rw [← assoc, leftUnitor_inv_naturality, assoc, whisker_exchange, assoc]
  rfl

def vertexToTotal (X : SimplexOp ⥤ Cochain) : X.obj root ⟶ realize.obj X :=
  liftZero _ ≫ coendIncl X ⦋0⦌

lemma vertexToTotal_map {X Y : SimplexOp ⥤ Cochain} (f : X ⟶ Y) :
    vertexToTotal X ≫ realize.map f = f.app root ≫ vertexToTotal Y := by
  rw [vertexToTotal, vertexToTotal, assoc, coendIncl_map, ← assoc (f.app root), lift_zero_natural,
      assoc]

lemma vertexToTotal_constant (X : Cochain) :
    vertexToTotal (constDiagram.obj X) = (includeConstantIso X).hom := by
  apply (cancel_mono (SimplicialTotal.constAug.app X)).mp
  refine Eq.trans ?_ (includeConstantIso X).hom_inv_id.symm
  erw [vertexToTotal, liftZero, assoc, assoc, coendIncl_constant, ← comp_whiskerRight_assoc,
    IsIso.inv_hom_id, id_whiskerRight, id_comp, Iso.inv_hom_id]
  rfl

def mapHomology {X Y : Cochain} (f : X ⟶ Y) (x : Morita.Cohomology X) :
    Morita.Cohomology Y := mapH f x

lemma mapHomology_comp {X Y Z : Cochain} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    mapHomology (f ≫ g) x = mapHomology g (mapHomology f x) := by unfold mapHomology; erw [mapH_comp]; rfl

lemma lift_face (X : Cochain) {i} (f g : ⦋0⦌ ⟶ i) (x : Morita.Cohomology (standardChains.obj ⦋0⦌ ⊗
        X)) :
    mapHomology (standardChains.map f ▸ᵂ X) x = mapHomology (standardChains.map g ▸ᵂ X) x := by
  let post : standardChains.obj i ⊗ X ⟶ _ := aug (Δstd.obj i) ▸ᵂ X
  have mono : Function.Injective (mapHomology post) :=
    ((quasi_iff_total _).mp ((trivialFib_weakEq (hasExtraDegeneracy_std i).trivialFib).whiskerRight X)).1
  have sq (k : ⦋0⦌ ⟶ i) : (standardChains.map k ▸ᵂ X) ≫ post = aug (Δstd.obj ⦋0⦌) ▸ᵂ X := by
    exact (comp_whiskerRight ..).symm.trans
      (congrArg (· ▸ᵂ X) (aug_nat (Δstd.map k)))
  apply mono
  rw [← mapHomology_comp, ← mapHomology_comp, sq f, sq g]

lemma faces (X : SimplexOp ⥤ Cochain) {i} (f g : ⦋0⦌ ⟶ i) (x : Morita.Cohomology (X.obj (op i))) :
    mapHomology (vertexToTotal X) (mapHomology (X.map f.op) x) = mapHomology (vertexToTotal X)
      (mapHomology (X.map g.op) x) := by
  unfold vertexToTotal
  rw [← mapHomology_comp, ← mapHomology_comp, ← assoc, ← assoc (X.map g.op),
    lift_zero_natural, lift_zero_natural, assoc, assoc, SimplicialTotal.dinatural, SimplicialTotal.dinatural,
    mapHomology_comp, mapHomology_comp, mapHomology_comp, mapHomology_comp, lift_face _ f g]

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open StrictBar SimplicialTotal SimplicialDGCat

open BigradedDG _root_.OAI.CategoryTheory.DG.DGCat Simplicial

variable {X : SimplexOp ⥤ DG.DGCat}

lemma enter_face {x : SimplicialDGCat.VertexObj X}
    {a : EndClass _ ((vertexSection X x).obj segment)} {b : EndClass _ x}
    {f : StrictBar.segment ⟶ root}
    (h : MapsClass (X.map f) a b) :
    mapClass (entry.app X) rfl b =
      mapHomology (vertexToTotal (SimplicialDGCat.homDiagram X x x))
        (mapHomology ((SimplicialDGCat.homDiagram X x x).map f) a) := by
  have hh :
      mapHomology ((SimplicialDGCat.homDiagram X x x).map f) a = mapHomology
        ((inclConstant X x x).app root) b := by
    have k := h.comp (MapsClass.here (X.map (path root)) b)
    rw [← X.map_comp] at k
    have e : f ≫ path root = f := by rw [path_root,comp_id]
    rw [e] at k
    exact k.sends
  have ee :
      entryHom X x x = (inclConstant X x x).app root ≫ vertexToTotal
        (SimplicialDGCat.homDiagram X x x) := by
    rw [entryHom, ← vertexToTotal_map, vertexToTotal_constant]
  rw [hh, ← mapHomology_comp, ← ee]
  rfl

lemma enter_faces {x : SimplicialDGCat.VertexObj X}
    {y : (X.obj segment).Obj} (e : (vertexSection X x).obj segment = y)
    {a : EndClass _ y} {b c : EndClass _ x}
    (h : MapsClass (X.map (face 0)) a b) (k : MapsClass (X.map (face 1)) a c) :
    mapClass (entry.app X) rfl b = mapClass (entry.app X) rfl c := by
  subst y
  rw [enter_face h, enter_face k]
  exact faces (SimplicialDGCat.homDiagram X x x) (face 0).unop (face 1).unop a

open Limits

lemma vertex_class (c : Cone X) {a : c.pt.Obj} {src : EndClass _ a}
    {dst : EndClass _ ((c.π.app root).obj a)} (h : HomologousEndpoints c a src dst) :
    mapClass (c.π.app root ≫ entry.app X) rfl src =
      mapClass (entry.app X) rfl dst := by
  refine (MapsClass.mapClass_comp (c.π.app root) (entry.app X) rfl rfl src).trans ?_
  obtain ⟨_, u, v⟩ := h
  exact enter_faces (obj_congr (c.w (path segment)) a) u v

lemma sends_cls {P Q : WithPotential} (f : P ⟶ Q) (a : P.cat.Obj) :
    mapClass f.hom rfl (P.P.cls a) = Q.P.cls (f.hom.obj a) := by
  change mapH (f.hom.map a a) (P.P.cls a) = _
  rw [Potential.cls, mapH_cl]
  exact Cochain.cl_congr _ (f.sends a)

lemma inclusion_class (P : SimplicialCurvedCat) (c : Cone (underlyingDiagram P)) {a : c.pt.Obj}
    {src : EndClass _ a}
    (h : HomologousEndpoints c a src ((P.obj root).P.cls ((c.π.app root).obj a))) :
    let j := c.π.app root ≫ (vertexMap.app P).hom
    mapClass j rfl src = (realizePotential.obj P).P.cls (j.obj a) :=
  (vertex_class c h).trans (sends_cls (vertexMap.app P) ((c.π.app root).obj a))

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved

section
open StrictBar SimplicialDGCat

/-- A class measured as curvature along an entry map. -/
def RepresentsCurvature {A : DG.DGCat} (P : WithPotential) (j : A ⟶ P.cat) {a : A.Obj}
    (u : EndClass A a) : Prop :=
  mapClass j rfl u = P.P.cls (j.obj a)

lemma RepresentsCurvature.pre {A B : DG.DGCat} {P : WithPotential} {j : A ⟶ P.cat} {f : B ⟶ A}
    {a : A.Obj} {u : EndClass A a} {b : B.Obj} {v : EndClass B b}
    (h : RepresentsCurvature P j u) (s : MapsClass f v u) : RepresentsCurvature P (f ≫ j) v := by
  obtain ⟨rfl, rfl⟩ := s
  exact (MapsClass.mapClass_comp f j rfl rfl v).trans h

namespace Resolution
variable {J : Type*} [Category* J] [HasProjections J] {G G' : SplitDiagram J DG.DGCat}

def Represents (X : Resolution G) (x : J)
    {a : (G.obj x).Obj} (u : EndClass _ a) : Prop :=
  RepresentsCurvature (realizePotential.obj (X.diagram.obj x)) (X.entry x) u

end Resolution
end

namespace SheetResolution
open StrictBar SimplicialDGCat SimplicialTotal _root_.OAI.CategoryTheory.DG.DGCat OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape
attribute [local instance] relativeDK

universe u v w t
variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]
  {F G : SplitDiagram (TotalContext C) DG.DGCat}

variable (C) in abbrev restrictRead :=
  (WeightedSites.forget_trim C false).preservesSlots.toPreservesCuts.pull DG.DGCat

variable (C) in abbrev restrictSplice :=
  (WeightedSites.splice_trim C).preservesSlots.toPreservesCuts.pull DG.DGCat

variable (b : Bar F) (p : StrandClass F)

def series : SimplicialCurvature.SimplicialDiagram (WeightedSites C false) := b.L ⋙ restrictSplice C

abbrev spliced := (WeightedSites.splice C).obj

def curvatureData : CurvatureData (series b) where
  κ n x := (b.dot p).κ n (spliced x)
  simplex f x := (b.dot p).simplex f (spliced x)
  active n {x y f} h a := by
    have e := (b.dot p).active n h (WeightedSites.carries_splice f) a
    rw [Units.val_one, Complex.ofReal_one, inv_one, one_smul] at e
    exact e
  split n {_ _ _ _ _} c :=
    (b.dot p).split n ((WeightedSites.splice_trim C).preservesSlots.cuts c)
  unit n {x} e := (b.dot p).zero n (spliced x) (fun i => isEmptyElim (α := Slot x) i)

abbrev start : (restrictRead C).obj F ⟶ (series b).obj root :=
  (restrictSplice C).map (b.intro.app root)

def resolution : Resolution ((restrictRead C).obj F) :=
  (curvatureData b p).resolution (start b)

lemma zeroAtVertex (x : WeightedSites C false) (h : x.Portless) :
    ZeroAtVertex ((resolution b p).diagram.obj x) :=
  (b.dot p).zero root (spliced x) h

open Limits

lemma isoTransitions_of_cone (P : SimplicialCurvedCat) (c : Cone (underlyingDiagram P))
    (h : ∀ n, IsIso (c.π.app n)) : IsoTransitions P := by
  intro n m f
  have : IsIso (c.π.app n ≫ (underlyingDiagram P).map f) := by
    rw [c.w]; exact h m
  have : IsIso (WithPotential.forget.map (P.map f)) :=
    IsIso.of_isIso_comp_left (c.π.app n) ((underlyingDiagram P).map f)
  exact isIso_of_reflects_iso (P.map f) WithPotential.forget

lemma isoTransitions (x : WeightedSites C false) (h : x.Portless) :
    IsoTransitions ((resolution b p).diagram.obj x) :=
  isoTransitions_of_cone ((resolution b p).diagram.obj x) (b.toSimplicialDiagram.coneAt (spliced x))
    (fun n => b.portless n (spliced x) h)

lemma dk_of_quasi (P : SimplicialCurvedCat) (c : Cone (underlyingDiagram P)) (h : QuasiIsoOnTotal c)
    (w : Function.Surjective (c.π.app root).obj) :
    DKEquivalence (c.π.app root ≫ (vertexMap.app P).hom) := by
  refine ⟨(ff_test c.π).mpr h, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := w i
  exact ⟨j, ⟨HCategory.toIso
    (Iso.refl (⟨(c.π.app root).obj j⟩ : HCategory true (realizePotential.obj P).cat))⟩⟩

lemma dk_entry (x : WeightedSites C false) : DKEquivalence ((resolution b p).entry x) :=
  dk_of_quasi ((resolution b p).diagram.obj x) (b.toSimplicialDiagram.coneAt (spliced x))
    (b.quasiIsoOnTotal (spliced x)) (b.objs root (spliced x)).2

lemma segalResolution (g : ((restrictRead C).obj F).Segal) :
    (resolution b p).SegalResolution :=
  ⟨g, dk_entry b p⟩

abbrev singleSheet {i : I} (d : Fin 2 → C i)
    (hs : shape (d 0) ≠ strand) (price : ℕ → ℝ) :
    WeightedSites C false where
  context := singleColor (d 0)
  site _ := hs
  weight _ := price

lemma represents_class {i : I} (d : Fin 2 → C i)
    (hs : shape (d 0) ≠ strand) (ha : shape (d 1) = strand)
    (price : ℕ → ℝ) (a : (F.obj (singleColor (d 0))).Obj)
    (z : PinIndex d → EndClass _ a) (h : PinClasses d hs ha p a z) :
    (resolution b p).Represents (singleSheet d hs price) (weightedClass d hs price z) :=
  inclusion_class ((resolution b p).diagram.obj (singleSheet d hs price))
    (b.toSimplicialDiagram.coneAt (weightedSite d hs price)) ((b.dot p).agrees d hs ha price a z h)

section
variable {b} {d : Bar G} (q : StrandClass G) {f : F ⟶ G}

def map (u : b.Map d f) (h : p.Keeps q f) :
    Resolution.Map (resolution b p) (resolution d q) where
  base := (restrictRead C).map f
  diagramMap := (curvatureData b p).diagramMap (curvatureData d q)
    (Functor.whiskerRight u.hom (restrictSplice C))
    (fun n x => u.respects p q h n (spliced x))
  square x := congrArg (·.app (spliced x)) (u.comm root)

end

section

variable (amp : BarConstruction C)

lemma map_id (w : AdmissibleInput F) (hf : p.Keeps p (𝟙 F)) :
    map p p (amp.map w w (𝟙 F)) hf =
      Resolution.Map.id (resolution (amp.bar w) p) :=
  Resolution.Map.ext ((restrictRead C).map_id _)
    (SplitDiagram.Hom.ext (funext fun x => CurvatureData.hom_ext (fun n =>
      congrArg (fun v => (v.app n).app (spliced x)) (amp.map_id w))))

lemma map_comp {K : SplitDiagram (TotalContext C) DG.DGCat}
    (q : StrandClass G) (r : StrandClass K) (u : AdmissibleInput F) (v : AdmissibleInput G)
      (w : AdmissibleInput K)
    (f : F ⟶ G) (g : G ⟶ K)
    (hf : p.Keeps q f) (hg : q.Keeps r g) (h : p.Keeps r (f ≫ g)) :
    map p r (amp.map u w (f ≫ g)) h =
      (map p q (amp.map u v f) hf).comp (map q r (amp.map v w g) hg) :=
  Resolution.Map.ext ((restrictRead C).map_comp _ _)
    (SplitDiagram.Hom.ext (funext fun x => CurvatureData.hom_ext (fun n =>
      congrArg (fun l => (l.app n).app (spliced x)) (amp.map_comp u v w f g))))

end

section
variable {b} {d : Bar G} (q : StrandClass G)
  {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
  {f : F ⟶ (mirrorContext s).obj G}

abbrev oppositeRestriction :=
  (WeightedSites.mirrorIndex_trim (m := false) s hs).preservesSlots.toPreservesCuts

def oppositeBase (f : F ⟶ (mirrorContext s).obj G) :
    (restrictRead C).obj F ⟶ SplitDiagram.postObj opp
      ((oppositeRestriction s hs).pullObj ((restrictRead C).obj G)) where
  app x := f.app x.context
  natural h := f.natural ((WeightedSites.forget_trim C false).preservesSlots.active h)
  unit e := f.unit ((WeightedSites.forget_trim C false).preservesSlots.blank _ e)
  split c := f.split ((WeightedSites.forget_trim C false).preservesSlots.cuts c)

def oppositeSeries (u : b.Mirror d s hs f) :
    series b ⟶ (series d ⋙ (oppositeRestriction s hs).pull _) ⋙ SplitDiagram.post _ opp where
  app n := {
    app x := (u.hom.app n).app (spliced x)
    natural h := (u.hom.app n).natural ((WeightedSites.splice_trim C).preservesSlots.active h)
    unit e := (u.hom.app n).unit ((WeightedSites.splice_trim C).preservesSlots.blank _ e)
    split c := (u.hom.app n).split ((WeightedSites.splice_trim C).preservesSlots.cuts c) }

  naturality _ _ g := SplitDiagram.Hom.ext (funext fun x =>
    congrArg (·.app (spliced x)) (u.hom.naturality g))

def oppositeDiagram (u : b.Mirror d s hs f) (h : p.RespectsMirror q s f) :
    (resolution b p).diagram ⟶ SplitDiagram.postObj (post WithPotential.opposite)
      ((resolution d q).pull (oppositeRestriction s hs)).diagram :=
  (curvatureData b p).oppositeMap ((curvatureData d q).pull (oppositeRestriction s hs))
    (oppositeSeries s hs u)
    (fun n x => u.respects p q h n (spliced x))

def oppositeMap (u : b.Mirror d s hs f) (h : p.RespectsMirror q s f) :
    Resolution.MapOver TwistComparison.opposite (resolution b p) ((resolution d q).pull
        (oppositeRestriction s hs)) where
  base := oppositeBase s hs f
  diagramMap := oppositeDiagram p q s hs u h
  square x := by
    have z := congrArg (·.app (spliced x)) (u.comm root)
    have c := comp_id ((u.hom.app root).app (spliced x))
    exact (congrArg (((b.intro.app root).app (spliced x)) ≫ ·) c).trans z

end

variable (k : ℝˣ)

variable (C) in abbrev scaleRestriction :=
  (WeightedSites.scaledMap_trim C false k).preservesSlots.toPreservesCuts

variable (C) in abbrev liftTo :
    WeightedSites.splice C ⟶ WeightedSites.scaledMap C false k ⋙ WeightedSites.splice C :=
  Functor.whiskerLeft (WeightedSites.splice C) (WeightedSites.liftTo C k)

abbrev lift_active (x : WeightedSites C false) : Active ((liftTo C k).app x) :=
  WeightedSites.liftTo_active k (spliced x)

def scaleSeries :
    series b ⟶ series b ⋙ (scaleRestriction C k).pull _ where
  app n := pullMapOfActive (WeightedSites.splice_trim C).preservesSlots.toPreservesCuts
    ((scaleRestriction C k).comp (WeightedSites.splice_trim C).preservesSlots.toPreservesCuts)
    (lift_active k) (b.L.obj n)
  naturality _ _ g := SplitDiagram.Hom.ext (funext fun x =>
    ((b.L.map g).natural (lift_active k x)).symm)

lemma scaleSeries_square (n : SimplexOp) (x : WeightedSites C false) :
    (b.intro.app n).app (spliced x) ≫ ((scaleSeries b k).app n).app x =
      (b.intro.app n).app (spliced ((WeightedSites.scaledMap C false k).obj x)) :=
  ((b.intro.app n).natural (lift_active k x)).symm.trans
    ((congrArg (· ≫ (b.intro.app n).app (spliced ((WeightedSites.scaledMap C false k).obj x)))
          (F.map_id x.context)).trans (id_comp _))

variable (K : ℂˣ) (hk : (K : ℂ) = ((k : ℝ) : ℂ)⁻¹)
include hk

lemma scaleSeries_sends (n : SimplexOp) (x : WeightedSites C false) :
    PreservesPotential ((curvatureData b p).κ n x)
      ((((curvatureData b p).pull (scaleRestriction C k)).κ n x).scale K)
      (((scaleSeries b k).app n).app x) := by
  intro i
  have e := (b.dot p).active n (lift_active k x) (WeightedSites.liftTo_carries k (spliced x)) i
  rw [← hk] at e
  exact e

def scaleDiagram :
    (resolution b p).diagram ⟶ SplitDiagram.postObj (post (WithPotential.scale K))
      ((resolution b p).pull (scaleRestriction C k)).diagram :=
  (curvatureData b p).scaleMap ((curvatureData b p).pull (scaleRestriction C k)) K
    (scaleSeries b k) (scaleSeries_sends b p k K hk)

def scaleMap :
    Resolution.MapOver (TwistComparison.scale K) (resolution b p) ((resolution b p).pull
        (scaleRestriction C k)) where
  base := Resolution.mapOverId (𝟙 ((restrictRead C).obj F))
  diagramMap := scaleDiagram b p k K hk
  square x := by
    have z := scaleSeries_square b k root x
    have c := comp_id (((scaleSeries b k).app root).app x)
    exact (congrArg ((b.intro.app root).app (spliced x) ≫ ·) c).trans
      (z.trans (id_comp _).symm)

end SheetResolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature
