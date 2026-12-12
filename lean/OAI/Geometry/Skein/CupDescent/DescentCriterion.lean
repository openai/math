import OAI.CategoryTheory.DG.MoritaTransport
import OAI.Geometry.Skein.CupDescent.ComparisonDiagrams
import OAI.Geometry.Skein.CupDescent.PathDiagrams

/-!
Compatibility of the pairing can be tested on representatives and transported along paths. This
gives a descent criterion for the cup comparison.
-/

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {A B : DGCat} {a b : A.Obj} {c d : B.Obj}
    {p : ArrowUnit A.marked.dg} {q : ArrowUnit B.marked.dg}

def homOfClass (s : ArrowUnit.RepresentsIso a b p) : GrassmannHomH A a b :=
  GrassmannH.pure s.iso.val

theorem homOfClass_eq (s : ArrowUnit.RepresentsIso a b p)
    (j : CategoryTheory.BigradedDG.Morita.CohomologyIso A.marked.dg a b)
    (e : p = ArrowUnit.ofIso j) :
    homOfClass s = GrassmannH.pure j.val :=
  congrArg (fun x => GrassmannH.pure (CategoryTheory.BigradedDG.Morita.CohomologyIso.val x))
    (ArrowUnit.ofIso_inj (s.arrowUnit_iso.trans e))

theorem homOfClass_one (s : ArrowUnit.RepresentsIso a a p) (e : p = 1) :
    homOfClass s = GrassmannH.ident A a :=
  homOfClass_eq s (.refl ..) (e.trans (ArrowUnit.ofIso_refl _).symm)

theorem via_homOfClass (s : ArrowUnit.RepresentsIso a b p) (t : ArrowUnit.RepresentsIso c d q)
    (f : A ⟶ B) (tone : (MarkedDG.strict f).arrowUnit p = q)
    (src : f.obj a = c) (dst : f.obj b = d) :
    HEq (GrassmannH.via f (homOfClass s)) (homOfClass t) := by
  subst c d
  have h : (MarkedDG.strict f).map s.iso.val = t.iso.val :=
    ArrowMonoid.tag_inj (congrArg Units.val
      (((congrArg (MarkedDG.strict f).arrowUnit s.arrowUnit_iso).trans tone).trans t.arrowUnit_iso.symm))
  rw [MarkedDG.strict_map] at h
  exact heq_of_eq ((GrassmannH.map_pure _ _).trans (congrArg GrassmannH.pure h))

end

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

abbrev pathFamily : UnspacedDiagram h Y → PathDiagramFamily (labelQuiver h Y) :=
  (pathEmbeddingFamily h Y).pathDiagramFamily

abbrev pathFamilyMap {X X' : UnspacedDiagram h Y} (f : X ⟶ X') :=
  (pathEmbeddingFamily h Y).pathDiagramFamilyMap f

private lemma map_congr {J : Type*} [Category* J] [HasProjections J]
    (X : SplitDiagram J DGCat) {a b : J} {f g : a ⟶ b} {hf : Active f} {hg : Active g}
    (e : f = g) : X.map hf = X.map hg := by cases e; rfl

private lemma split_congr {J : Type*} [Category* J] [HasProjections J]
    (X : SplitDiagram J DGCat) {a b c : J} {p p' : a ⟶ b} {q q' : a ⟶ c}
    {d : Cuts p q} {d' : Cuts p' q'}
    (e : p = p') (e' : q = q') : X.split d = X.split d' := by cases e; cases e'; rfl

namespace CupData

variable {S : CupData h Y} {X : UnspacedDiagram h Y} {a : S.UnspacedObjects X}

def pathTarget (S : CupData h Y) (X : UnspacedDiagram h Y) (m) :
    PointedTarget.Map ((S.cospan m).evalDiagram (pullSpacing.obj X))
      ((S.s m).pointedTarget ((pathFamily X).obj (S.i m))) where
  src := 𝟙 _
  tgt := 𝟙 _
  comm := map_congr X (PointedCospan.forgetSpacing_concatMap Y (S.i m) (S.s m))
  preservesPoint := DGCat.obj_congr (map_congr X (PointedCospan.forgetSpacing_unitMap Y (S.i m) (S.s m))) _

theorem pathTarget_split (S : CupData h Y) (X : UnspacedDiagram h Y) (m) :
    (pullSpacing.obj X).split (S.cuts m) =
      ((pathFamily X).obj (S.i m)).split (double_cuts (S.s m).vertexString) :=
  split_congr X (PointedCospan.forgetSpacing_left Y (S.i m) (S.s m))
    (PointedCospan.forgetSpacing_right Y (S.i m) (S.s m))

def pointedHom (P : PointedHoms a) (m) : (pathFamily X).PointedHom (S.i m) (S.s m) (a m) :=
  (S.pathTarget X m).send rfl (P m)

abbrev pairingOfSpan (r : RepresentingSpan a) :=
  unspacedLabelsPairingDiagram h Y r.left.base r.right.base

abbrev spanApex (r : RepresentingSpan a) (m) := r.tip.base.obj (S.field m)

abbrev sourceObj (r : RepresentingSpan a) (m) := (pairingOfSpan r).start (S.i m) (S.s m) (a m)

abbrev targetObj (r : RepresentingSpan a) (m) := (pairingOfSpan r).stop (S.i m) (S.s m) (a m)

variable (r : RepresentingSpan a) (m : S.M)

theorem sourceObj_eq : sourceObj r m = (r.left.base.app _).obj ((negativeUnspaced a).mark m) :=
  congrArg (fun z => (r.left.base.app _).obj (Prod.snd z))
    (DGCat.obj_congr (S.pathTarget_split X m).symm (a m))

theorem targetObj_eq : targetObj r m = (r.right.base.app _).obj ((positiveUnspaced a).mark m) :=
  congrArg (fun z => (r.right.base.app _).obj (Prod.fst z))
    (DGCat.obj_congr (S.pathTarget_split X m).symm (a m))

theorem sourceObj_says :
    ArrowUnit.RepresentsIso (sourceObj r m) (targetObj r m) (MarkedFamily.roofComponent r m) := by
  rw [sourceObj_eq, targetObj_eq]
  exact MarkedFamily.representsIso_roofComponent r m

def spanHom : GrassmannHomH (spanApex r m) (sourceObj r m) (targetObj r m) :=
  homOfClass (sourceObj_says r m)

theorem spanHom_eq (j : CategoryTheory.BigradedDG.Morita.CohomologyIso (spanApex r m).marked.dg
      (sourceObj r m) (targetObj r m))
    (e : MarkedFamily.roofComponent r m = ArrowUnit.ofIso j) :
    spanHom r m = GrassmannH.pure j.val :=
  homOfClass_eq _ _ e

end CupData

end

end OAI.Geometry.Skein.CupDescent

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.PointedTarget.Map
open _root_.CategoryTheory

lemma send_square {x y z w : PointedTarget}
    (f : Map x y) (g : Map y w) (u : Map x z) (v : Map z w)
    (e : f.tgt ≫ g.tgt = u.tgt ≫ v.tgt)
    {a b c d}
    (hab : f.src.obj a = b) (hbd : g.src.obj b = d)
    (hac : u.src.obj a = c) (hcd : v.src.obj c = d) (p : x.PointedHom a) :
    g.send hbd (f.send hab p) = v.send hcd (u.send hac p) := by
  rw [send_comp, send_comp]
  exact send_congr e _

end CategoryTheory.DG.PointedTarget.Map

namespace Geometry.Skein.CupDescent
open OAI.CategoryTheory.DG

lemma DegreeFunction.Same.refl (D : ColorQuiver) (c : DegreeFunction D) : Same D.refl c c :=
  fun _ _ => rfl

def PairingDiagram.Square.push {D : ColorQuiver} {X Y T U : PathDiagramFamily D}
    {B : PairingDiagram X T} {B' : PairingDiagram Y U}
    {f : PathDiagramFamily.Map D.refl X Y} {g : PathDiagramFamily.Map D.refl T U}
    {K : PathRepFunctor} {c : DegreeFunction D}
    (e : Square B B' f g) (Q : AlgebraRep.Resolution)
    (hx : X.SegalCof) (hy : Y.SegalCof) (wf : f.Weak) (wg : g.Weak)
    (p : B.RepComparison K c) :
    { q : B'.RepComparison K c // e.Sync (.refl _ _) p q } :=
  have h : ∀ i x, DGCat.MoritaEquivalence ((f.envelopingAlgebra.app i).app x) :=
    fun i x => wf i ((PathColor.double _).obj x)
  have b := wf.shiftedRepresentation hx hy K (DegreeFunction.Same.refl D c)
  have d := e.quasi wg
  ⟨p.push Q h b d, p.commutesOnH_push Q h b d⟩

end Geometry.Skein.CupDescent

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

lemma weakPathFamily {X X' : UnspacedDiagram h Y} {f : X ⟶ X'} (w : WeakEq f) :
    (pathFamilyMap f).Weak :=
  (pathEmbeddingFamily h Y).weak (fun t => DGCat.DKEquivalence.morita (w t))

namespace CupData

variable {S : CupData h Y} {X X' : UnspacedDiagram h Y} {a : S.UnspacedObjects X}
  {b : S.UnspacedObjects X'}
  {r : RepresentingSpan a} {s : RepresentingSpan b} {K : PathRepFunctor}

abbrev RepComparison (K : PathRepFunctor) (r : RepresentingSpan a) :=
  (pairingOfSpan r).RepComparison K (boundaryDegree h Y)

def RealizesHoms (p : RepComparison K r) (P : PointedHoms a) : Prop :=
  ∀ m : S.M, (pairingOfSpan r).Represents p (S.i m) (S.s m) (a m) (pointedHom P m) (spanHom r m)

def HasRealization (K : PathRepFunctor) (r : RepresentingSpan a) (P : PointedHoms a) : Prop :=
  ∃ p : RepComparison K r, RealizesHoms p P

structure MapOfSpans (r : RepresentingSpan a) (s : RepresentingSpan b)
    (f : X ⟶ X') (g : r.tip.base ⟶ s.tip.base) : Prop where
  unspacedEquivalence : UnspacedEquivalence a b f
  we : WeakEq g
  left : r.left.base ≫ g = (unspacedReflection h Y).map f ≫ s.left.base
  right : r.right.base ≫ g = f ≫ s.right.base
  color (m : S.M) :
    (MarkedDG.strict (g.app (S.field m))).arrowUnit (MarkedFamily.roofComponent r m) = MarkedFamily.roofComponent s m

namespace MapOfSpans

variable {f : X ⟶ X'} {g : r.tip.base ⟶ s.tip.base} (e : MapOfSpans r s f g)
include e

lemma square :
    PairingDiagram.Square (pairingOfSpan r) (pairingOfSpan s) (pathFamilyMap f) (pathFamilyMap g) :=
  (reflectionCompatibility h Y).pairingDiagram_square e.left e.right

lemma sourceObj_map (m : S.M) : (g.app (S.field m)).obj (sourceObj r m) = sourceObj s m := by
  rw [sourceObj_eq, sourceObj_eq]
  exact (congrArg (fun u : (negativeUnspaced a).base ⟶ s.tip.base => (u.app (S.field m)).obj
        ((negativeUnspaced a).mark m))
    e.left).trans (congrArg (s.left.base.app (S.field m)).obj (e.unspacedEquivalence.markedEquivalence.hit_neg m))

lemma targetObj_map (m : S.M) : (g.app (S.field m)).obj (targetObj r m) = targetObj s m := by
  rw [targetObj_eq, targetObj_eq]
  exact (congrArg (fun u : (positiveUnspaced a).base ⟶ s.tip.base => (u.app (S.field m)).obj
        ((positiveUnspaced a).mark m))
    e.right).trans (congrArg (s.right.base.app (S.field m)).obj (e.unspacedEquivalence.markedEquivalence.hit_pos m))

lemma spanHom_map (m : S.M) :
    HEq (GrassmannH.via (g.app (S.field m)) (spanHom r m)) (spanHom s m) :=
  via_homOfClass _ _ _ (e.color m) (e.sourceObj_map m) (e.targetObj_map m)

variable {P : PointedHoms a} {P' : PointedHoms b}
  (hP : ∀ m, ((S.cospan m).map (pullSpacing.map f)).send (e.unspacedEquivalence.hit m) (P m) = P' m)
include hP

lemma pointedHom_map (m : S.M) :
    (((pathFamilyMap f).app (S.i m)).compositionMap (S.s m)).send (e.unspacedEquivalence.hit m)
      (pointedHom P m) = pointedHom P' m := by
  unfold pointedHom
  rw [← hP]
  exact PointedTarget.Map.send_square (S.pathTarget X m)
    (((pathFamilyMap f).app (S.i m)).compositionMap (S.s m))
    ((S.cospan m).map (pullSpacing.map f)) (S.pathTarget X' m)
    rfl rfl (e.unspacedEquivalence.hit m) (e.unspacedEquivalence.hit m) rfl (P m)

lemma realizesHoms_iff {p : RepComparison K r} {q : RepComparison K s}
    (t : e.square.Sync (.refl _ _) p q) :
    RealizesHoms p P ↔ RealizesHoms q P' :=
  forall_congr' fun m => t.iff (weakPathFamily e.we) (e.unspacedEquivalence.hit m)
    (e.pointedHom_map hP m) (e.spanHom_map m)

lemma hasRealization_iff (Q : AlgebraRep.Resolution)
    (hx : (pathFamily X).SegalCof) (hy : (pathFamily X').SegalCof) :
    HasRealization K r P ↔ HasRealization K s P' := by
  have wf := weakPathFamily e.unspacedEquivalence.we
  have wg := weakPathFamily e.we
  constructor
  · rintro ⟨p, l⟩
    obtain ⟨q, t⟩ := e.square.push Q hx hy wf wg p
    exact ⟨q, (e.realizesHoms_iff hP t).mp l⟩
  · rintro ⟨q, l⟩
    obtain ⟨p, t⟩ := e.square.pull (.refl _ _) hx hy wf wg q
    exact ⟨p, (e.realizesHoms_iff hP t).mpr l⟩

end MapOfSpans

lemma hasRealization_reflect (Q : AlgebraRep.Resolution)
    (hx : (pathFamily X).SegalCof) (hy : (pathFamily X').SegalCof)
    {f : X ⟶ X'} (p : UnspacedEquivalence a b f) (A : MarkedComparison a) :
    HasRealization K (p.pullSpan s) A.pointedHoms ↔ HasRealization K s
      (p.markedEquivalence.send A).pointedHoms :=
  have e : MapOfSpans (p.pullSpan s) s f (𝟙 s.tip.base) :=
    ⟨p, WeakEq.id _, rfl, rfl, fun m => (MarkedDG.id_arrowUnit _).trans (p.color_pullSpan s m)⟩
  e.hasRealization_iff (fun _ => rfl) Q hx hy

lemma hasRealization_le (Q : AlgebraRep.Resolution)
    (hx : (pathFamily X).SegalCof) {u : RepresentingSpan a} (rel : r.Refines u)
      (P : PointedHoms a) :
    HasRealization K r P ↔ HasRealization K u P := by
  obtain ⟨g, w, l, h, c⟩ := (MarkedFamily.le_iff r u).mp rel
  have e : MapOfSpans r u (𝟙 X) g :=
    ⟨⟨WeakEq.id _, fun _ => rfl⟩, w, l, h, c⟩
  exact e.hasRealization_iff (fun _ => PointedTarget.Map.refl_send _) Q hx hx

lemma hasRealization_of_eq (Q : AlgebraRep.Resolution)
    (hx : (pathFamily X).SegalCof) (st : RightRoof.AdmitsFractions (positiveUnspaced a))
    {u : RepresentingSpan a} (e : r.toHomotopy = u.toHomotopy) (P : PointedHoms a) :
    HasRealization K r P → HasRealization K u P :=
  st.respects (fun r => HasRealization K r P) (fun rel => hasRealization_le Q hx rel P) e

end CupData
end Geometry.Skein.CupDescent

end

end OAI

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

namespace CupData

variable {S : CupData h Y}

structure ResolvedObjects {X : UnspacedDiagram h Y} (a : S.UnspacedObjects X) : Prop where
  segalCof : (pathFamily X).SegalCof
  stable : RightRoof.AdmitsFractions (positiveUnspaced a)
  localizedMap : Function.Bijective (restrictMap a)

variable {X X' : UnspacedDiagram h Y}
  {a : S.UnspacedObjects X} {b : S.UnspacedObjects X'} {K : PathRepFunctor}

def Representable (K : PathRepFunctor) (A : MarkedComparison a) :=
  ∃ r : RepresentingSpan a, restrictMap a r.toHomotopy = A.localizedMap ∧
    HasRealization K r A.pointedHoms

theorem representable_iff (Q : AlgebraRep.Resolution)
    (ha : ResolvedObjects a) (A : MarkedComparison a) {r : RepresentingSpan a}
      (e : restrictMap a r.toHomotopy = A.localizedMap) :
    Representable K A ↔ HasRealization K r A.pointedHoms :=
  ⟨fun ⟨_, d, s⟩ => hasRealization_of_eq Q ha.segalCof ha.stable
      (ha.localizedMap.1 (d.trans e.symm)) _ s,
    fun s => ⟨_, e, s⟩⟩

theorem representable_compare (Q : AlgebraRep.Resolution)
    (ha : ResolvedObjects a) (hb : (pathFamily X').SegalCof)
    {f : X ⟶ X'} (p : UnspacedEquivalence a b f)
    (A : MarkedComparison a) {B : MarkedComparison b} (k : p.markedEquivalence.send A = B)
    {s : RepresentingSpan b} (e : restrictMap b s.toHomotopy = B.localizedMap) :
    Representable K A ↔ HasRealization K s B.pointedHoms := by
  subst B
  exact (representable_iff Q ha A (p.restrictMap_pullSpan_agrees s A e)).trans
    (hasRealization_reflect Q ha.segalCof hb p A)

theorem representable_agrees (Q : AlgebraRep.Resolution)
    (ha : ResolvedObjects a) (hb : ResolvedObjects b)
    {f : X ⟶ X'} (p : UnspacedEquivalence a b f)
    (A : MarkedComparison a) (B : MarkedComparison b) (k : p.markedEquivalence.send A = B) :
    Representable K A ↔ Representable K B := by
  obtain ⟨d, hd⟩ := hb.localizedMap.2 B.localizedMap
  obtain ⟨s, rfl⟩ := hb.stable.roof d
  exact (representable_compare Q ha hb.segalCof p A k hd).trans (representable_iff Q hb B hd).symm

structure InvariantCondition (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) where
  admissible : SpacedDiagram h Y → Prop
  change : ∀ ⦃X X'⦄ {f : X ⟶ X'}, WeakEq f → (admissible X ↔ admissible X')

variable {C : InvariantCondition h Y}

structure Resolution (C : InvariantCondition h Y) (S : CupData h Y) where
  R : UnspacedDiagram h Y ⥤ UnspacedDiagram h Y
  out : R ⟶ 𝟭 _
  label : ∀ {X}, S.UnspacedObjects X → S.UnspacedObjects (R.obj X)
  hit : ∀ {X} (a : S.UnspacedObjects X), UnspacedEquivalence (label a) a (out.app X)
  move : ∀ {X X'} {a : S.UnspacedObjects X} {b : S.UnspacedObjects X'} {f},
    UnspacedEquivalence a b f → UnspacedEquivalence (label a) (label b) (R.map f)
  flex : ∀ {X}, C.admissible (pullSpacing.obj X) → ∀ a : S.UnspacedObjects X, ResolvedObjects (label a)

namespace Resolution

variable (j : Resolution C S)

def Test (K : PathRepFunctor) (A : MarkedComparison a) :=
  Representable K ((j.hit a).markedEquivalence.recv A)

theorem reads (Q : AlgebraRep.Resolution)
    (h : C.admissible (pullSpacing.obj X)) (w : (pathFamily X).SegalCof)
    (A : MarkedComparison a) {r : RepresentingSpan a} (e : restrictMap a r.toHomotopy =
        A.localizedMap) :
    j.Test K A ↔ HasRealization K r A.pointedHoms :=
  representable_compare Q (j.flex h a) w (j.hit a) _ ((j.hit a).markedEquivalence.send_recv _) e

theorem test_transport (Q : AlgebraRep.Resolution)
    {f : X ⟶ X'} (p : UnspacedEquivalence a b f) (h : C.admissible (pullSpacing.obj X))
    (A : MarkedComparison a) (B : MarkedComparison b) (k : p.markedEquivalence.send A = B) :
    j.Test K A ↔ j.Test K B := by
  have h' := (C.change p.markedEquivalence.we).mp h
  refine representable_agrees Q (j.flex h a) (j.flex h' b) (j.move p) _ _ ?_
  have e : pullSpacing.map (j.R.map f) ≫ pullSpacing.map (j.out.app X') =
      pullSpacing.map (j.out.app X) ≫ pullSpacing.map f :=
    (pullSpacing.map_comp ..).symm.trans ((congrArg pullSpacing.map (j.out.naturality f)).trans
      (pullSpacing.map_comp (j.out.app X) f))
  apply (j.hit b).markedEquivalence.bijective.1
  rw [MarkedEquivalence.send_recv, (j.move p).markedEquivalence.square _
      (j.hit a).markedEquivalence p.markedEquivalence e, MarkedEquivalence.send_recv, k]

end Resolution

structure Descent (C : InvariantCondition h Y) (S : CupData h Y) where
  replace : SpacedDiagram h Y ⥤ SpacedDiagram h Y
  descend : SpacedDiagram h Y ⥤ UnspacedDiagram h Y
  back : replace ⟶ 𝟭 _
  give : replace ⟶ descend ⋙ pullSpacing
  label : ∀ {X}, S.SpacedObjects X → S.SpacedObjects (replace.obj X)
  hit : ∀ {X} (a : S.SpacedObjects X), MarkedEquivalence (label a) a (back.app X)
  move : ∀ {X X'} {a : S.SpacedObjects X} {b : S.SpacedObjects X'} {f},
    MarkedEquivalence a b f → MarkedEquivalence (label a) (label b) (replace.map f)
  send : ∀ {X}, C.admissible X → WeakEq (give.app X)
  derives : Homotopical descend
  triangle (X : UnspacedDiagram h Y) : C.admissible (pullSpacing.obj X) →
    ∃ (Z : UnspacedDiagram h Y) (f : descend.obj (pullSpacing.obj X) ⟶ Z) (g : X ⟶ Z),
      WeakEq f ∧ WeakEq g ∧ give.app _ ≫ pullSpacing.map f = back.app _ ≫ pullSpacing.map g

theorem square_hit {D D' Z Z' : SpacedDiagram h Y}
    {a : S.SpacedObjects D} {a' : S.SpacedObjects D'} {b : S.SpacedObjects Z}
      {b' : S.SpacedObjects Z'}
    {u : D ⟶ Z} {v : D' ⟶ Z'} {f : D ⟶ D'} {g : Z ⟶ Z'}
    (h : MarkedEquivalence a b u) (p : MarkedEquivalence a a' f) (k : MarkedEquivalence a' b' v)
    (e : u ≫ g = f ≫ v) (m : S.M) :
    (g.app _).obj (b m) = b' m :=
  (congrArg (g.app _).obj (h.hit m).symm).trans
    ((congrArg (fun w : D ⟶ Z' => (w.app _).obj (a m)) e).trans ((p.comp k).hit m))

structure DescentCriterion (C : InvariantCondition h Y) (S : CupData h Y) (K : PathRepFunctor) where
  Test {X : SpacedDiagram h Y} : C.admissible X → ∀ {a : S.SpacedObjects X}, MarkedComparison a → Prop
  test_transport : ∀ {X X'} {a : S.SpacedObjects X} {b : S.SpacedObjects X'}
    {f : X ⟶ X'} (p : MarkedEquivalence a b f)
    (h : C.admissible X) (h' : C.admissible X')
    (A : MarkedComparison a) (B : MarkedComparison b), p.send A = B →
    (Test h A ↔ Test h' B)
  iff_realizable : ∀ {X} {a : S.UnspacedObjects X}
    (h : C.admissible (pullSpacing.obj X)), (pathFamily X).SegalCof →
    ∀ (A : MarkedComparison a) (r : RepresentingSpan a), restrictMap a r.toHomotopy = A.localizedMap →
    (Test h A ↔ HasRealization K r A.pointedHoms)

namespace Descent

variable (v : Descent C S) (j : Resolution C S) (Q : AlgebraRep.Resolution)

section
variable {D D' : SpacedDiagram h Y} {a : S.SpacedObjects D} {b : S.SpacedObjects D'}
    (hd : C.admissible D)

abbrev spot (a : S.SpacedObjects D) : S.UnspacedObjects (v.descend.obj D) :=
  post (v.give.app D) (v.label a)

include hd

theorem transit (a : S.SpacedObjects D) :
    MarkedEquivalence (v.label a) (v.spot a) (v.give.app D) :=
  .posted _ (v.send hd)

def cast (A : MarkedComparison a) : MarkedComparison (v.spot a) :=
  (v.transit hd a).send ((v.hit a).recv A)

theorem test_of_comparison (a : S.SpacedObjects D) :
    C.admissible (pullSpacing.obj (v.descend.obj D)) :=
  (C.change (v.send hd)).mp ((C.change (v.hit a).we).mpr hd)

include Q in
theorem test_transport {u : D ⟶ D'} (p : MarkedEquivalence a b u) (hd' : C.admissible D')
    (A : MarkedComparison a) (B : MarkedComparison b) (e : p.send A = B) :
    j.Test K (v.cast hd A) ↔ j.Test K (v.cast hd' B) := by
  have g : v.give.app D ≫ pullSpacing.map (v.descend.map u) = v.replace.map u ≫ v.give.app D' :=
    (v.give.naturality u).symm
  have t : UnspacedEquivalence (v.spot a) (v.spot b) (v.descend.map u) :=
    ⟨v.derives p.we, square_hit (v.transit hd a) (v.move p) (v.transit hd' b) g⟩
  have m : (v.move p).send ((v.hit a).recv A) = (v.hit b).recv B := by
    apply (v.hit b).bijective.1
    rw [MarkedEquivalence.send_recv, (v.move p).square _ (v.hit a) p (v.back.naturality u),
        MarkedEquivalence.send_recv, e]
  refine j.test_transport Q t (v.test_of_comparison hd a) _ _ ?_
  unfold cast
  rw [(v.transit hd a).square _ (v.move p) (v.transit hd' b) g, m]

end

include Q in
theorem agree (h : C.admissible (pullSpacing.obj X)) (A : MarkedComparison a) :
    j.Test K (v.cast h A) ↔ j.Test K A := by
  obtain ⟨Z, f, g, w, w', e⟩ := v.triangle X h
  let b : S.UnspacedObjects Z := post (pullSpacing.map g) a
  have t' : UnspacedEquivalence a b g := ⟨w', fun _ => rfl⟩
  have t : UnspacedEquivalence (v.spot a) b f :=
    ⟨w, square_hit (v.transit h a) (v.hit a) t'.markedEquivalence e⟩
  refine (j.test_transport Q t (v.test_of_comparison h a) _ (t'.markedEquivalence.send A) ?_).trans
    (j.test_transport Q t' h _ _ rfl).symm
  unfold cast
  rw [(v.transit h a).square _ (v.hit a) t'.markedEquivalence e, MarkedEquivalence.send_recv]

def descentCriterion (v : Descent C S) (j : Resolution C S) (Q : AlgebraRep.Resolution)
    (K : PathRepFunctor) :
    DescentCriterion C S K where
  Test h _ A := j.Test K (v.cast h A)
  test_transport p h := v.test_transport j Q h p
  iff_realizable h w A _ e := (v.agree j Q h A).trans (j.reads Q h w A e)

end Descent
end CupData

end

end OAI.Geometry.Skein.CupDescent
