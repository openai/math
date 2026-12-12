import OAI.CategoryTheory.DG.SegalLifts
import OAI.Geometry.Skein.MirrorComparison.MarkedSections
import OAI.Geometry.Skein.QuantumGrading
import OAI.Geometry.Skein.ReflectedComposition.Transport

/-!
A lifted marking is compatible with its comparison map when it induces the required pairing on
singleton objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupDescent
open OAI.CategoryTheory.DG.RepLift

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

section
variable {J J' : Type*} [Category* J] [Category* J'] [HasProjections J] [HasProjections J']
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  {F : J' ⥤ J} {Q : D ⥤ DGCat} [Q.Braided] {A : SplitDiagram J D}

abbrev CategoryTheory.DG.RepDiagram.reindex (P : RepDiagram Q A)
    (h : PreservesCuts F) : RepDiagram Q (h.pullObj A) :=
  RepDiagram.pack (h.pullObj P.total)

end

open OAI.Geometry.Skein.ReflectedComposition OAI.CategoryTheory.DG.TotalRepOver

structure Geometry.Skein.MirrorComparison.MarkingData
    (E : Geometry.Skein.MirrorComparison.UnframedDiagram h Y) where
  K : SplitLift (fixedDiagram E)
  clear : K.SplitQuasiIso
  cartesian {P : Topology.Prism} (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    Cartesian forgetRep (K.total.map (fixedCospan a).active)
  cocartesian {P : Topology.Prism} (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    Cocartesian forgetRep (K.total.map (fixedCospan a).pointMap_active)

namespace Geometry.Skein.MirrorComparison.MarkingData

variable {E : UnframedDiagram h Y}

def ofService (s : ArityRecursion h Y) (K : SplitLift (fixedDiagram E))
    (u : s.recursion.IsBicartesian K.total.activeCat) (c : K.SplitQuasiIso) :
    MarkingData E where
  K := K
  clear := c
  cartesian a := Recursion.PullCartesian.of_pullClosure u.pullCartesian (fixedCospan_collar a s)
  cocartesian a := Recursion.PushCocartesian.of_pushClosure u.pushCocartesian (fixedCospan_sleeve a s)

variable (k : MarkingData E)

abbrev pairedMarking : SplitLift (MirrorComparison.paired E) :=
  k.K.reindex (doubleToFixedS h Y)

def singletonMarking (a : MirrorComparison.Color h Y P) :
    RepresentableLift ((fixedCospan a).evalDiagram (fixedDiagram E))
      (k.K.rep (fixedCospan a).src) (k.K.rep (fixedCospan a).tgt) where
  stack := k.K.structureMaps.map (fixedCospan a).active
  unit := (k.K.total.unit (fixedCospan a).emptyBase).inv ≫
    k.K.total.map (fixedCospan a).pointMap_active
  point := rfl
  cartesian := k.cartesian a
  cocartesian := (Cocartesian.ofIso _).comp (k.cocartesian a)

end Geometry.Skein.MirrorComparison.MarkingData

variable [Geometry.Skein.CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : Geometry.Skein.MirrorComparison.ComparisonSpan (Geometry.Skein.MirrorComparison.framedDiagram
      Y F)}

abbrev Geometry.Skein.MirrorComparison.alignedObjects (r : Mirror F)
    (t : Geometry.Skein.MirrorComparison.ComparisonSpan
      (Geometry.Skein.MirrorComparison.framedDiagram Y F)) :=
  t.alignedObjects (Geometry.Skein.MirrorComparison.mirrorIso Y r)

abbrev Geometry.Skein.MirrorComparison.GradedMarking (r : Mirror F)
    (t : Geometry.Skein.MirrorComparison.ComparisonSpan
      (Geometry.Skein.MirrorComparison.framedDiagram Y F))
    (k : Geometry.Skein.MirrorComparison.MarkingData t.E) :=
  RepLift.MarkedSection (Geometry.Skein.MirrorComparison.alignedObjects r t)
    (k.pairedMarking.reindex (eraseSpacingS h Y)) t.pairedForgetMap

def Geometry.Skein.MirrorComparison.CompatibleMarks
    {k : Geometry.Skein.MirrorComparison.MarkingData t.E}
    (m : Geometry.Skein.MirrorComparison.GradedMarking r t k)
    (e : Geometry.Skein.CupCap.CupSystem r) :=
  ∀ {P : Topology.Prism} (a : Geometry.Skein.MirrorComparison.Color h Y P)
    (d : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram t.B).src.Obj)
    (l : (Geometry.Skein.MirrorComparison.alignedObjects r t).accepts
        (x := Geometry.Skein.MirrorComparison.singleton a) d)
      (w : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram t.B).PointedHom d),
    RealizesCup t e a d w → m.get (x := Geometry.Skein.MirrorComparison.singleton a) d l =
      ⟨eraseObj t a d, (k.singletonMarking a).classEquiv _ (output t a d w)⟩

def Geometry.Skein.MirrorComparison.HasGradedMarkings (e : Geometry.Skein.CupCap.CupSystem r)
    (t : Geometry.Skein.MirrorComparison.ComparisonSpan
      (Geometry.Skein.MirrorComparison.framedDiagram Y F)) :
    Prop :=
  ∀ k : Geometry.Skein.MirrorComparison.MarkingData t.E, ∃ m :
    Geometry.Skein.MirrorComparison.GradedMarking r t k, m.Natural ∧
    Geometry.Skein.MirrorComparison.CompatibleMarks m e

end

end OAI

/-! ## Marked comparisons -/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section

variable {A A' : UnframedDiagram h Y}
    {P : SplitLift A} {Q : SplitLift A'} {f : A ⟶ A'}

abbrev pullbackLayer (P : SplitLift A) :=
  P.reindex (eraseSpacingS h Y)

abbrev pullbackLayerMap (g : P.Hom Q f) :
    (pullbackLayer P).Hom (pullbackLayer Q) (below.map f) :=
  RepDiagram.packHom (((eraseSpacingS h Y).pull TotalRep).map g.total)

end

variable {W : FramedDiagram h Y} {t : ComparisonSpan W}

abbrev ComparisonSpan.access (t : ComparisonSpan W) {A : UnframedDiagram h Y}
    (v : MirrorComparison.paired t.E ⟶ A) :=
  t.pairedForgetMap ≫ below.map v

lemma ComparisonSpan.access_comp {A A' : UnframedDiagram h Y}
    (v : MirrorComparison.paired t.E ⟶ A) (f : A ⟶ A') :
    t.access v ≫ below.map f = t.access (v ≫ f) := rfl

variable {F : GlobalDiagram h} {r : Mirror F}

abbrev Marking (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F))
    {A : UnframedDiagram h Y} (v : MirrorComparison.paired t.E ⟶ A) (P : SplitLift A) :=
  RepLift.MarkedSection (alignedObjects r t) (pullbackLayer P) (t.access v)

structure MarkedComparison (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F)) where
  A : UnframedDiagram h Y
  v : MirrorComparison.paired t.E ⟶ A
  layer : SplitLift A
  marking : MirrorComparison.Marking r t v layer

variable {t : ComparisonSpan (framedDiagram Y F)} {A : UnframedDiagram h Y}
  {v : MirrorComparison.paired t.E ⟶ A} {P : SplitLift A}

abbrev markedComparisonOf (m : MirrorComparison.Marking r t v P) : MarkedComparison r t :=
  ⟨A, v, P, m⟩

def MarkedComparison.Step (s t' : MarkedComparison r t) : Prop :=
  ∃ (f : s.A ⟶ t'.A) (g : s.layer.Hom t'.layer f),
    s.v ≫ f = t'.v ∧
    (∀ x, FiberQuasi (g.total.app x)) ∧
    RepLift.MarkedSection.Carries (pullbackLayerMap g) s.marking t'.marking

abbrev MarkedComparison.IsEquivalent := Relation.EqvGen (MarkedComparison.Step (r := r) (t := t))

abbrev shiftedRepresentation {E : UnframedDiagram h Y} (k : MarkingData E)
    (w : QuantumGrading h Y) :=
  k.pairedMarking.shift w.grading

abbrev SourceMarking (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F))
    (k : MarkingData t.E) (w : QuantumGrading h Y) :=
  MirrorComparison.Marking r t (𝟙 _) (shiftedRepresentation k w)

variable [CylinderReparam.IntervalOperations]

def TransportedMarks {k : MarkingData t.E} {w : QuantumGrading h Y}
    (m : SourceMarking r t k w) (e : CupCap.CupSystem r) : Prop :=
  ∀ {P'} (a : MirrorComparison.Color h Y P') d l u, ReflectedComposition.RealizesCup t e a d u →
    m.value (x := MirrorComparison.singleton a) d l =
      GrassmannH.shift (w.grading.val ((eraseSpacing h Y).obj (MirrorComparison.singleton a)))
        ((k.singletonMarking a).classEquiv _ (ReflectedComposition.output t a d u))

def LiftedMarks (m : MirrorComparison.Marking r t v P) (b : CompatibleComparison t
      (mirrorIso Y r)) :
    Prop :=
  ∀ {P'} (a : MirrorComparison.Color h Y P') d l, ∃ j : b.RelatedIso a d,
    HEq (m.value (x := MirrorComparison.singleton a) d l) (GrassmannH.pure j.val.val)

end

end OAI.Geometry.Skein.MirrorComparison

/-! ## Tracking invariant -/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

private lemma fiberQuasi_comp_iff_right {X Y Z : TotalRep} (f : X ⟶ Y)
    (hf : FiberQuasi f) (d : DGCat.DKEquivalence f.base) (g : Y ⟶ Z) :
    FiberQuasi (f ≫ g) ↔ FiberQuasi g :=
  ⟨fun w => (DGCat.splitGenerates_weakEq_iff _).mp d.morita.2 g.hom
      ((WeakEq.right hf).mp ((fiberQuasi_comp_iff ..).mp w)),
    hf.comp⟩

attribute [local instance] DGCat.relativeDK

section

variable {J : Type*} [Category* J] [HasProjections J]
    {A B : SplitDiagram J DGCat} {P : SplitLift A} {Q : SplitLift B}

lemma clear_iff {f : A ⟶ B} (d : WeakEq f)
    (g : P.Hom Q f) (hg : ∀ x, FiberQuasi (g.total.app x)) :
    P.SplitQuasiIso ↔ Q.SplitQuasiIso := by
  have e {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
      FiberQuasi (P.total.split c) ↔ FiberQuasi (Q.total.split c) := by
    rw [← fiberQuasi_comp_iff_right _ (hg x) (d x), g.total.split]
    exact ((hg y).tensor (hg z)).left.symm
  exact ⟨fun h _ _ _ _ _ c => (e c).mp (h c), fun h _ _ _ _ _ c => (e c).mpr (h c)⟩

end

section Pairing

variable {A : DGCat} {U V W : DGModule A}

def Pairing (U : DGModule A) (lit : ∀ d, GrassmannH (U.C d) → Prop)
    {acc : A.Obj → Prop} (mark : ∀ d, acc d → GrassmannH (V.C d)) : Prop :=
  ∃ f : DerivedHom U V, IsIso f ∧ ∀ d l w, lit d w → DerivedHom.mapModuleH f w = mark d l

variable {lit : ∀ d, GrassmannH (U.C d) → Prop}
    {acc : A.Obj → Prop}
    {m : ∀ d, acc d → GrassmannH (V.C d)}
    {n : ∀ d, acc d → GrassmannH (W.C d)}

theorem Pairing.post (g : DerivedHom V W) [IsIso g]
    (h : ∀ d l, DerivedHom.mapModuleH g (m d l) = n d l) :
    Pairing U lit m → Pairing U lit n :=
  fun ⟨f, i, p⟩ => ⟨f ≫ g, inferInstance, fun d l w hw => by
    rw [DerivedHom.mapModuleH_comp, p d l w hw, h]⟩

theorem pairing_iff (g : V ⟶ W) (hg : WeakEq g)
    (h : ∀ d l, GrassmannH.arrow (g.app d) (m d l) = n d l) :
    Pairing U lit m ↔ Pairing U lit n := by
  have := hg.isIso
  refine ⟨Pairing.post (ho g) ?_, Pairing.post (inv (ho g)) ?_⟩
  · intro d l
    rw [DerivedHom.mapModuleH_ho, h]
  · intro d l
    rw [← h, ← DerivedHom.mapModuleH_ho, ← DerivedHom.mapModuleH_comp, IsIso.hom_inv_id,
        DerivedHom.mapModuleH_id]

end Pairing

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}
    {A B : UnframedDiagram h Y} {P : SplitLift A} {Q : SplitLift B}
    {u : MirrorComparison.paired t.B ⟶ below.obj A}

abbrev pulledRepresentation (P : SplitLift A) (u : MirrorComparison.paired t.B ⟶ below.obj A)
    (x : SpacedBoundaries h Y) :=
  DGModule.restrict (u.app x) ((pullbackLayer P).rep x)

abbrev twistedPair (t : ComparisonSpan (framedDiagram Y F)) {P'}
    (a : MirrorComparison.Color h Y P') :=
  ((singletonTest a).evalDiagram t.B).shiftedRepresentable (weight a)

def representsShiftedCup (t : ComparisonSpan (framedDiagram Y F)) (e : CupCap.CupSystem r)
    {P'} (a : MirrorComparison.Color h Y P') d (s : GrassmannH ((twistedPair t a).C d)) :=
  ∃ w, RepresentsCup a t.main d e w ∧ s = PointedTarget.shiftClass _ _ w

def UniformPairing (m : RepLift.MarkedSection (alignedObjects r t) (pullbackLayer P) u)
    (e : CupCap.CupSystem r) : Prop :=
  ∀ {P'} (a : MirrorComparison.Color h Y P'),
    Pairing (twistedPair t a) (representsShiftedCup t e a)
      (V := pulledRepresentation P u (MirrorComparison.singleton a))
        (fun d l => m.value (x := MirrorComparison.singleton a) d l)

variable {e : CupCap.CupSystem r} {f : A ⟶ B}

lemma uniformPairing_iff {u' : MirrorComparison.paired t.B ⟶ below.obj B}
    (g : P.Hom Q f)
    (leg : u ≫ below.map f = u')
    (hg : ∀ x, FiberQuasi (g.total.app x))
    {m : RepLift.MarkedSection (alignedObjects r t) (pullbackLayer P) u}
    {n : RepLift.MarkedSection (alignedObjects r t) (pullbackLayer Q) u'}
    (p : RepLift.MarkedSection.Carries (pullbackLayerMap g) m n) :
    UniformPairing m e ↔ UniformPairing n e := by
  subst u'
  let z := u ≫ below.map f
  let b (x : SpacedBoundaries h Y) : pulledRepresentation P u x ⟶ pulledRepresentation Q z x :=
    (DGModule.pull (u.app x)).map ((pullbackLayerMap g).app x)
  have hb (x : SpacedBoundaries h Y) : WeakEq (b x) :=
    fun d => hg ((eraseSpacing h Y).obj x) ((u.app x).obj d)
  have hw {x : SpacedBoundaries h Y} d l :
      GrassmannH.arrow ((b x).app d) (m.value (x := x) d l) = n.value (x := x) d l :=
    eq_of_heq (p.value d l)
  exact ⟨fun h _ a => (pairing_iff _ (hb _) hw).mp (h a),
    fun h _ a => (pairing_iff _ (hb _) hw).mpr (h a)⟩

variable {o : MarkedComparison r t} {v : MirrorComparison.paired t.E ⟶ A}
  {v' : MirrorComparison.paired t.E ⟶ B}

/-- In reach of an origin mark, retaining all properties. -/
def HasMarkedPairing (o : MarkedComparison r t) (e : CupCap.CupSystem r)
    (v : MirrorComparison.paired t.E ⟶ A) (P : SplitLift A) : Prop :=
  P.SplitQuasiIso ∧ ∃ m : MirrorComparison.Marking r t v P,
    MarkedComparison.IsEquivalent o (markedComparisonOf m) ∧ m.Natural ∧ UniformPairing m e

lemma hasMarkedPairing_iff (g : P.Hom Q f) (leg : v ≫ f = v') (d : WeakEq f)
    (hg : ∀ x, FiberQuasi (g.total.app x)) :
    HasMarkedPairing o e v P ↔ HasMarkedPairing o e v' Q := by
  have w : t.access v ≫ below.map f = t.access v' := by rw [ComparisonSpan.access_comp,leg]
  let a := pullbackLayerMap g
  have ha (x) : FiberQuasi (a.total.app x) := hg _
  constructor
  · rintro ⟨c, m, h, r, s⟩
    let n := m.forward a w
    have p : RepLift.MarkedSection.Carries a m n := RepLift.MarkedSection.carries_forward a m w
    exact ⟨(clear_iff d g hg).mp c, n, .trans _ _ _ h (.rel _ _ ⟨f, g, leg, hg, p⟩),
      p.natural r, (uniformPairing_iff g w hg p).mp s⟩
  · rintro ⟨c, n, h, r, s⟩
    obtain ⟨m, p⟩ := RepLift.MarkedSection.exists_backward a ha n w
    exact ⟨(clear_iff d g hg).mpr c, m, .trans _ _ _ h (.symm _ _ (.rel _ _ ⟨f, g, leg, hg, p⟩)),
      (p.natural_iff ha).mpr r, (uniformPairing_iff g w hg p).mpr s⟩

end

end OAI.Geometry.Skein.MirrorComparison
