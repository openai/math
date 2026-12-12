import OAI.CategoryTheory.DG.MarkedBimodule.Spans
import OAI.Geometry.Skein.Collar.GuidedPaths

/-!
The comparison span transports cohomology and lifts selected labels. Exact squares persist under
this transport.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing

variable {h : PhaseMode}

open OAI.CategoryTheory.DG.MarkedBimodule

variable {F : SpatialAlgebra.GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
    (S : ComparisonSpan F E)

namespace MarkedObject

variable (E)

def geometricFiber (F : SpatialAlgebra.GlobalDiagram h) (a : BoundaryColor h) :
    PointedDGCat (MarkedObject E a) :=
  ⟨(SpatialAlgebra.phasedFiber F a.site).toCategory, MarkedObject.wire⟩

def classFiber (a : BoundaryColor h) : PointedDGCat (MarkedObject E a) :=
  ⟨E.obj ctx⟦a⟧, MarkedObject.label⟩

end MarkedObject

namespace ComparisonSpan

def comparisonArc (a : BoundaryColor h) :
    DKSpan (MarkedObject.geometricFiber E F a) (MarkedObject.classFiber E a) where
  apex := ⟨(S.closedFiber a).toCategory, MarkedObject.closedExpression⟩
  fst := PointedDGCat.strict (S.toGeometric a) MarkedObject.wire_eq
  snd := PointedDGCat.strict (S.toClasses a) MarkedObject.label_eq
  fst_dk := (MarkedDG.dk_strict _).mpr (S.dk_toGeometric a)
  snd_dk := (MarkedDG.dk_strict _).mpr (S.dk_toClasses a)

def phaseMorphism (a : BoundaryColor h) :
    MarkedBimodule.PureEquiv (MarkedObject.geometricFiber E F a) (MarkedObject.classFiber E a) :=
  (S.comparisonArc a).pureEquiv

theorem realizes_phaseMorphism (a : BoundaryColor h) :
    (S.comparisonArc a).Realizes (S.phaseMorphism a) :=
  (S.comparisonArc a).realizes_pureEquiv

end ComparisonSpan

variable {K : Type*} {a b c : BoundaryColor h}

namespace MarkedObject

def geometricFamily (F : SpatialAlgebra.GlobalDiagram h) (x : K → MarkedObject E a) :
    PointedDGCat K :=
  (geometricFiber E F a).reindex x

def classFamily (x : K → MarkedObject E a) : PointedDGCat K :=
  (classFiber E a).reindex x

end MarkedObject

open MarkedObject

namespace ComparisonSpan

def inducedSpan (x : K → MarkedObject E a) :
    MarkedBimodule.PureEquiv (geometricFamily F x) (classFamily x) :=
  (S.phaseMorphism a).reindex x

lemma realizes_inducedSpan (x : K → MarkedObject E a) :
    ((S.comparisonArc a).reindex x).Realizes (S.inducedSpan x) :=
  (S.realizes_phaseMorphism a).reindex x

lemma one_phaseMorphism (x : K → MarkedObject E a) (y : K → MarkedObject E b)
    (t : UnaryExpression a b) (hstub : ∀ k, t.act (x k).closedExpression = (y k).closedExpression)
    (f : geometricFamily F x ⟶ geometricFamily F y)
    (g : classFamily x ⟶ classFamily y)
    (hf : f.map = MarkedDG.strict (SpatialAlgebra.phasedUnary F t.uno))
    (hg : g.map = MarkedDG.strict (E.map t.erased)) :
    f.markedGraph ◆ₛ (S.inducedSpan y).hom ≈ₛ (S.inducedSpan x).hom ◆ₛ g.markedGraph := by
  refine (S.realizes_inducedSpan x).commutes (S.realizes_inducedSpan y) (PointedDGCat.strict (S.unaryMap t) hstub) f g
    ?_ ?_
  · rw [hf]
    exact (MarkedDG.strict_comp ..).symm.trans
      ((congrArg MarkedDG.strict (S.unaryMap_toGeometric t).symm).trans (MarkedDG.strict_comp ..))
  · rw [hg]
    exact (MarkedDG.strict_comp ..).symm.trans
      ((congrArg MarkedDG.strict (S.unaryMap_toClasses t).symm).trans (MarkedDG.strict_comp ..))

attribute [local instance] DGCat.relativeDK

include S in
lemma dk_peel (a b : BoundaryColor h) :
    DGCat.DKEquivalence (E.splitPartition (ContextPartition.first a ctx⟦b⟧)) := by
  change WeakEq (E.splitPartition (ContextPartition.first a ctx⟦b⟧))
  rw [← WeakEq.right (show WeakEq (S.toClassesPair a b) from S.dk_toClassesPair a b),
      ← S.separate_toClasses]
  exact WeakEq.comp (S.dk_separate a b) (WeakEq.tensor (S.dk_toClasses a) (S.dk_toClasses b))

end ComparisonSpan

namespace MarkedObject

def pairedClasses (x : K → MarkedObject E a) (y : K → MarkedObject E b) : PointedDGCat K :=
  ⟨E.obj ctx⟦a, b⟧, fun k => (x k).both (y k)⟩

def peel (x : K → MarkedObject E a) (y : K → MarkedObject E b) :
    pairedClasses x y ⟶ (classFamily x).tensor (classFamily y) :=
  PointedDGCat.strict (E.splitPartition (ContextPartition.first a ctx⟦b⟧)) fun _ => peel_both _ _

end MarkedObject

namespace ComparisonSpan

variable (x : K → MarkedObject E a) (y : K → MarkedObject E b)

include S in
lemma peel_dk : MarkedDG.DKEquivalence (peel x y).map :=
  (MarkedDG.dk_strict _).mpr (S.dk_peel a b)

private def pairedFiber : PointedDGCat K :=
  ⟨(S.pairFiber a b).toCategory, fun k => ((x k).closedExpression, (y k).closedExpression)⟩

private def pairedClassMap : S.pairedFiber x y ⟶ pairedClasses x y :=
  PointedDGCat.strict (S.toClassesPair a b) fun k => (both_stereo (x k) (y k)).symm

private lemma pack_toGeometric (t : BinaryExpression a b c) :
    MarkedDG.strict (S.separate a b) ≫
      (MarkedDG.strict (S.toGeometric a) ⊗ₘ MarkedDG.strict (S.toGeometric b)) ≫
        S.isLocal.phasedBinary t.two =
      MarkedDG.strict (S.binaryMap t) ≫ MarkedDG.strict (S.toGeometric c) := by
  rw [← S.binaryAction_toGeometric, S.separate_binaryAction_assoc]

private lemma pack_toClasses :
    MarkedDG.strict (S.toClassesPair a b) ≫ MarkedDG.strict (E.splitPartition (ContextPartition.first a ctx⟦b⟧)) =
      MarkedDG.strict (S.separate a b) ≫
      (MarkedDG.strict (S.toClasses a) ⊗ₘ MarkedDG.strict (S.toClasses b)) := by
  rw [← MarkedDG.strict_tensor, ← MarkedDG.strict_comp, ← MarkedDG.strict_comp,
      S.separate_toClasses]

lemma two_phaseMorphism (z : K → MarkedObject E c) (t : BinaryExpression a b c)
    (hstub : ∀ k, t.act (x k).closedExpression (y k).closedExpression = (z k).closedExpression)
    (f : (geometricFamily F x).tensor (geometricFamily F y) ⟶ geometricFamily F z)
    (g : pairedClasses x y ⟶ classFamily z)
    (hf : f.map = S.isLocal.phasedBinary t.two)
    (hg : g.map = MarkedDG.strict (E.map t.erased)) :
    f.markedGraph ◆ₛ (S.inducedSpan z).hom ≈ₛ
      ((S.inducedSpan x).hom ⊠ₛ (S.inducedSpan y).hom) ◆ₛ
        ((peel x y).isEquivalence (S.peel_dk x y)).inv ◆ₛ g.markedGraph := by
  refine ((S.realizes_inducedSpan x).tensor (S.realizes_inducedSpan y)).commutes_of_refinement (S.realizes_inducedSpan z)
    (Z := S.pairedFiber x y)
    (PointedDGCat.strict (S.separate a b) (fun _ => rfl)) (PointedDGCat.strict (S.binaryMap t) hstub)
    f (peel x y) g (S.pairedClassMap x y) ?_ (S.pack_toClasses) ?_
    ((MarkedDG.dk_strict _).mpr (S.dk_separate a b)) (S.peel_dk x y)
  · rw [hf]
    exact S.pack_toGeometric t
  · rw [hg]
    exact (MarkedDG.strict_comp ..).symm.trans
      ((congrArg MarkedDG.strict (S.binaryMap_toClasses t).symm).trans (MarkedDG.strict_comp ..))

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing

variable {h : PhaseMode}

variable {F : Geometry.Skein.SpatialAlgebra.GlobalDiagram h}
  {E : SplitDiagram (TermContext (Geometry.Skein.Collar.BoundaryColor h)) DGCat}
    {a b c : Geometry.Skein.Collar.BoundaryColor h}

variable (S : Geometry.Skein.Collar.ComparisonSpan F E)

private opaque Geometry.Skein.Collar.ComparisonSpan.transferHomology_hidden (x y : Geometry.Skein.Collar.MarkedObject E a) :
    {f : CategoryTheory.BigradedDG.Morita.CohomologyMap ((Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).homComplex x.wire y.wire)
      ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).homComplex x.label y.label) //
      f = (S.phaseMorphism a).mapHomology (s := x) (t := y)} :=
  ⟨_, rfl⟩

def Geometry.Skein.Collar.ComparisonSpan.transferHomology
    (x y : Geometry.Skein.Collar.MarkedObject E a) :
    CategoryTheory.BigradedDG.Morita.CohomologyMap
      ((Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).homComplex x.wire y.wire)
      ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).homComplex
          x.label y.label) :=
  (S.transferHomology_hidden x y).val

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_eq
    (x y : Geometry.Skein.Collar.MarkedObject E a) :
    S.transferHomology x y = (S.phaseMorphism a).mapHomology (s := x) (t := y) :=
  (S.transferHomology_hidden x y).property

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_bij
    (x y : Geometry.Skein.Collar.MarkedObject E a) :
    Function.Bijective (S.transferHomology x y) := by
  rw [transferHomology_eq]
  exact (S.phaseMorphism a).mapHomology_bij x y

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_one
    (x : Geometry.Skein.Collar.MarkedObject E a) :
    S.transferHomology x x ((Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).one x.wire) =
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one x.label := by
  rw [transferHomology_eq]
  exact (S.phaseMorphism a).mapHomology_one x

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_mul
    (x y z : Geometry.Skein.Collar.MarkedObject E a)
    (q : (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).cohomHom y.wire z.wire)
    (p : (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).cohomHom x.wire y.wire) :
    S.transferHomology x z (q ⋄ p) = S.transferHomology y z q ⋄ S.transferHomology x y p := by
  simp only [transferHomology_eq]
  exact (S.phaseMorphism a).mapHomology_mul (s := x) (t := y) (u := z) _ _

open OAI.CategoryTheory.BigradedDG

lemma CategoryTheory.DG.PointedDGCat.strict_mapHomology {K : Type*}
    {X Y : PointedDGCat K} (g : X.cat ⟶ Y.cat)
    (h : ∀ k, g.obj (X.mark k) = Y.mark k) (s t : K)
    (x : X.dg.cohomHom (X.mark s) (X.mark t)) :
    (PointedDGCat.strict g h).mapHomology s t x = mapH (DGCat.on g (h s) (h t)) x := by
  obtain ⟨Y, y⟩ := Y
  change X.cat ⟶ Y at g
  change ∀ k, g.obj (X.mark k) = y k at h
  have hh : (fun k => g.obj (X.mark k)) = y := funext h
  subst y
  exact MarkedDG.strict_map _ _

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_pin
    (x y : Geometry.Skein.Collar.MarkedObject E a)
    (p : (S.closedFiber a).cohomHom x.closedExpression y.closedExpression) :
    S.transferHomology x y (mapH (DGCat.on (S.toGeometric a) x.wire_eq y.wire_eq) p) =
      mapH (DGCat.on (S.toClasses a) x.label_eq y.label_eq) p := by
  rw [transferHomology_eq]
  exact (congrArg ((S.phaseMorphism a).mapHomology (s := x) (t := y))
      (PointedDGCat.strict_mapHomology
    (X := (S.comparisonArc a).apex) (Y := Geometry.Skein.Collar.MarkedObject.geometricFiber E F a) (S.toGeometric a)
    Geometry.Skein.Collar.MarkedObject.wire_eq x y p).symm).trans <|
      ((S.realizes_phaseMorphism a).mapHomology (s:=x) (t:=y) p).trans <|
        PointedDGCat.strict_mapHomology (X := (S.comparisonArc a).apex) (Y := Geometry.Skein.Collar.MarkedObject.classFiber E a)
          (S.toClasses a) Geometry.Skein.Collar.MarkedObject.label_eq x y p

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_pin_closedExpression
    (x y : Geometry.Skein.Collar.ClosedExpression a) (p : (S.closedFiber a).cohomHom x y) :
    S.transferHomology (x.markedObject E) (y.markedObject E) (mapH ((S.toGeometric a).map x y) p) =
      mapH ((S.toClasses a).map x y) p :=
  S.transferHomology_pin ..

open OAI.Geometry.Skein.Collar.MarkedObject

lemma Geometry.Skein.Collar.ComparisonSpan.inducedSpan_realizes_transferHomology {K : Type*}
    (x : K → Geometry.Skein.Collar.MarkedObject E a) (s t) :
    (S.inducedSpan x).hom.RealizesMap (s := s) (t := t) (S.transferHomology (x s) (x t)) := by
  rw [transferHomology_eq]
  exact fun z => ((S.phaseMorphism a).realizesMap (s := x s) (t := x t)) z

open OAI.CategoryTheory.DG.MarkedBimodule in
lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_wave {K : Type*}
    (u : K → Geometry.Skein.Collar.MarkedObject E a)
    (v : K → Geometry.Skein.Collar.MarkedObject E b)
    (l : geometricFamily F u ⟶ geometricFamily F v) (r : classFamily u ⟶ classFamily v)
    (e : MarkedBimodule.DerivedIso (l.markedGraph ◆ₛ (S.inducedSpan v).hom)
      ((S.inducedSpan u).hom ◆ₛ r.markedGraph))
    (x y) (p : (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).cohomHom (u x).wire
        (u y).wire) :
    S.transferHomology (v x) (v y) (l.mapHomology x y p) = r.mapHomology x y
      (S.transferHomology (u x) (u y) p) := by
  have m := (e.realizesMap (l.realizesMap.comp (S.inducedSpan_realizes_transferHomology v x y))).eq
    ((S.inducedSpan_realizes_transferHomology u x y).comp r.realizesMap) ((S.inducedSpan u).isEquivalence.universalLeft.comp r.universalLeft)
  exact DFunLike.congr_fun m p

open OAI.CategoryTheory.DG.MarkedBimodule in
lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_square {K : Type*}
    (u : K → Geometry.Skein.Collar.MarkedObject E a)
    (v : K → Geometry.Skein.Collar.MarkedObject E b)
    (l : geometricFamily F u ⟶ geometricFamily F v) (r : classFamily u ⟶ classFamily v)
    (e : l.markedGraph ◆ₛ (S.inducedSpan v).hom ≈ₛ (S.inducedSpan u).hom ◆ₛ r.markedGraph)
    (x y) (p : (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).cohomHom (u x).wire (u y).wire)
    (q : (Geometry.Skein.SpatialAlgebra.phasedFiber F b.site).cohomHom (v x).wire (v y).wire)
    (w : (Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).cohomHom (u x).label (u y).label →
      (Morita.IndexedCategory.ofCategory (E.obj ctx⟦b⟧)).cohomHom (v x).label (v y).label)
    (eq : l.mapHomology x y p = q) (ew : ∀ k, r.mapHomology x y k = w k) :
    S.transferHomology (v x) (v y) q = w (S.transferHomology (u x) (u y) p) := by
  subst q
  exact (S.transferHomology_wave u v l r e x y p).trans (ew _)

lemma Geometry.Skein.Collar.ComparisonSpan.transferHomology_unaryExpression
    (t : Geometry.Skein.Collar.UnaryExpression a b)
    (f : Morita.QuasiFunctor (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site)
        (Geometry.Skein.SpatialAlgebra.phasedFiber F b.site) t.uno.obj)
    (hf : f.markedMap = MarkedDG.strict (Geometry.Skein.SpatialAlgebra.phasedUnary F t.uno))
    (x y : Geometry.Skein.Collar.MarkedObject E a)
    (p : (Geometry.Skein.SpatialAlgebra.phasedFiber F a.site).cohomHom x.wire y.wire) :
    S.transferHomology (x.one t) (y.one t) (f.mapCohomology p) =
      mapH ((E.map t.erased).map x.label y.label) (S.transferHomology x y p) := by
  let u := fun x : Geometry.Skein.Collar.MarkedObject E a => x
  let v := @one h E a b t
  let l : geometricFamily F u ⟶ geometricFamily F v := ⟨f.markedMap, fun _ => rfl⟩
  let r : classFamily u ⟶ classFamily v := PointedDGCat.strict (E.map t.erased) fun _ => rfl

  exact S.transferHomology_square (fun x => x) (@one h E a b t) l r
    (S.one_phaseMorphism (fun x => x) (@one h E a b t) t (fun _ => rfl) l r hf rfl)
    x y p (f.mapCohomology p)
    (mapH ((E.map t.erased).map x.label y.label)) rfl (MarkedDG.strict_map _)

end

end OAI

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function OAI.CategoryTheory.DG SpatialAlgebra
open EnhancedSewing

variable {h : PhaseMode} {a : BoundaryColor h} {F : GlobalDiagram h}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan F E)

open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.CategoryTheory.DG.ArrowMonoid
open OAI.CategoryTheory.BigradedDG

private lemma obtain_arrow {X Y : MarkedDG} (g : X ⟶ Y) (f : X.Obj → Y.Obj) (hg : g.obj = f) :
    ∃ b : Morita.QuasiFunctor X.dg Y.dg f, b.markedMap = g := by
  subst f
  exact ⟨_, MarkedDG.rep_marked g⟩

private lemma points {I : Type} {A : DGCat} (f : I → A.Obj) {i j}
    (p : (Morita.IndexedCategory.ofCategory (DGCat.induced f)).cohomHom i j) :
    (strict (DGCat.inducedInclusion f)).map p = p :=
  (MarkedDG.strict_map ..).trans (DFunLike.congr_fun mapH_id _)

variable {I : Type}

theorem exists_fullyFaithful_lift (x : I → MarkedObject E a) :
    ∃ b : Morita.QuasiFunctor ((phasedFiber F a.site).restrict (fun i => (x i).wire))
        (Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)) (fun i => (x i).label),
      b.FullyFaithful ∧ ∀ {i j} p, b.mapCohomology (i := i) (i' := j) p = S.transferHomology (x i)
        (x j) p := by
  obtain ⟨t, rfl⟩ : ∃ t : I → ClosedExpression a, x = (fun i => (t i).markedObject E) :=
    ⟨_, funext fun _ => MarkedObject.ext rfl⟩
  let f i := (t i).wire
  let P := strict (DGCat.inducedInclusion (A := (phasedFiber F a.site).toCategory) f)
  have ff : MarkedDG.QuasiFullyFaithful (strict (S.toGeometric a)) :=
    ((MarkedDG.Q_dk _).mpr (S.dk_toGeometric a)).1
  obtain ⟨l, hl⟩ := obtain_arrow (ff.lift P t (fun _ => rfl)) t (ff.lift_obj P t (fun _ => rfl))
  have hP : l.markedMap ≫ strict (S.toGeometric a) = P := by
    rw [hl]
    exact ff.lift_comp ..
  obtain ⟨b, hb⟩ := obtain_arrow
    (l.markedMap ≫ strict (S.toClasses a)) (fun i => ((t i).markedObject E).label) rfl
  have eq {i j} (p) :
      b.mapCohomology (i := i) (i' := j) p = S.transferHomology ((t i).markedObject E) ((t j).markedObject E) p := by
    let q := l.markedMap.map p
    have e : mapH ((S.toGeometric a).map (t i) (t j)) q = p := by
      have hh := congrArg (fun g => MarkedDG.Hom.monoidMap g (tag p)) hP
      dsimp only at hh
      rw [MarkedDG.Hom.monoidMap_tag, MarkedDG.comp_map, MarkedDG.strict_map,
          MarkedDG.Hom.monoidMap_tag] at hh
      exact (tag_inj hh).trans (points _ _)
    have hh := congrArg (fun g => MarkedDG.Hom.monoidMap g (tag p)) hb
    dsimp only at hh
    rw [MarkedDG.Hom.monoidMap_tag, MarkedDG.marked_map, MarkedDG.Hom.monoidMap_tag,
        MarkedDG.comp_map, MarkedDG.strict_map] at hh
    refine (tag_inj hh).trans ((S.transferHomology_pin_closedExpression (t i) (t j) q).symm.trans
        ?_)
    exact congrArg _ e
  refine ⟨b, ?_, eq⟩
  intro i j
  exact (funext (eq (i := i) (j := j))).symm ▸ S.transferHomology_bij _ _

include S

lemma like_of_wire (x y : MarkedObject E a) (e : x.wire = y.wire) :
    (E.obj ctx⟦a⟧).bundled.Isomorphic x.label y.label := by
  have : Morita.CohomologyIso (phasedFiber F a.site) x.wire y.wire := by rw [e]; exact Morita.CohomologyIso.refl ..
  refine ⟨⟨_, (S.transferHomology x y).graded this.degree, _,
        (S.transferHomology y x).graded this.inv_degree, ?_, ?_⟩⟩
  · exact (S.transferHomology_mul ..).symm.trans
      ((congrArg _ this.inverse_laws.1).trans (S.transferHomology_one _))
  · exact (S.transferHomology_mul ..).symm.trans
      ((congrArg _ this.inverse_laws.2).trans (S.transferHomology_one _))

theorem generates_of_wire (x : I → MarkedObject E a)
    (hw : Surjective (fun i => (x i).wire)) :
    (E.obj ctx⟦a⟧).bundled.Generates (fun i => (x i).label) := by
  refine Morita.BundledCategory.generates_iff.mpr fun u =>
    (Morita.BundledCategory.generates_iff.mp (S.dk_toClasses a).morita.2 u).bind ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨i, e⟩ := hw s.wire
  exact .isomorphic (.of ⟨i, rfl⟩) (S.like_of_wire (x i) (s.markedObject E) e)

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedBimodule EnhancedSewing
open MarkedObject

variable {h : PhaseMode} {B : SpatialAlgebra.PhasePair}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan (B.globalDiagram h) E) (R : B.Reflection)

variable {a b c : BoundaryColor h} {K : Type*} (x : K → MarkedObject E a) (y : K → MarkedObject E b)

lemma toSpatialPair_one (f : UnaryExpression a c) :
    (S.inducedSpan x).HasCommutingLifts (S.inducedSpan (fun k => (x k).one f))
      (R.diskAction.one f.uno) (E.map f.erased) := by
  refine ⟨⟨_, fun _ => rfl⟩, PointedDGCat.strict _ (fun _ => rfl), rfl, rfl, ?_⟩
  exact S.one_phaseMorphism _ _ f (fun _ => rfl) _ _ (R.diskAction_unary_markedMap _) rfl

def pairPhaseMorphism : PureEquiv
    ((geometricFamily (B.globalDiagram h) x).tensor (geometricFamily (B.globalDiagram h) y))
      (pairedClasses x y) :=
  ((S.inducedSpan x).tensor (S.inducedSpan y)).trans
    ((peel x y).isEquivalence (S.peel_dk x y)).pureEquiv.symm

lemma toSpatialPair_two (f : BinaryExpression a b c) :
    (S.pairPhaseMorphism x y).HasCommutingLifts (S.inducedSpan (fun k => (x k).two f (y k)))
      (R.diskAction.binaryOp f.two) (E.map f.erased) := by
  let z := fun k => (x k).two f (y k)
  let l :
      (geometricFamily (B.globalDiagram h) x).tensor (geometricFamily (B.globalDiagram h) y) ⟶
        geometricFamily (B.globalDiagram h) z :=
    ⟨(R.diskAction.binaryOp f.two).markedMap, fun _ => rfl⟩
  let r : pairedClasses x y ⟶ classFamily z := PointedDGCat.strict (E.map f.erased) (fun _ => rfl)
  refine ⟨l, r, rfl, rfl, ?_⟩
  exact (S.two_phaseMorphism x y z f (fun _ => rfl) l r (R.diskAction_binary_markedMap _) rfl).trans
    (MarkedBimodule.assoc ..).symm

end

end OAI.Geometry.Skein.Collar.ComparisonSpan
