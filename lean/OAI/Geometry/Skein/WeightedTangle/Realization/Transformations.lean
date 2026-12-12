import OAI.CategoryTheory.DG.CoherentSections.Transport
import OAI.Geometry.Skein.WeightedTangle.InputLifting
import OAI.Geometry.Skein.WeightedTangle.OppositeTransport
import OAI.Geometry.Skein.WeightedTangle.Realization.SiteMaps

/-!
A transformation of evaluations acts on marked inputs and on comparison isomorphisms, including
passage to the opposite interpretation.
-/

/-! `OperationEvaluation` change. A `EvaluationTransformation` covers `SystemMap` and
`LabelAction` on the value isos. Defined in both variances, isos themselves are covariant. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {g : SiteTransformation} {r : Bool}

abbrev SiteTransformation.stationaryOp (g : SiteTransformation) (A : StationaryOp t s) :
    StationaryOp (fun i => g.site (t i)) (g.site s) :=
  g.movingOp A

lemma SiteTransformation.stationaryOp_var (g : SiteTransformation) (t : ∀ i, Site (L i)) (i) :
    g.stationaryOp (.var t i) = .var _ i :=
  (g.sub.map _).variable_eq (Families.bundleSites (fun i => .const (t i))) i

lemma SiteTransformation.map_arrow (g : SiteTransformation) (A : StationaryOp t s) :
    g.move.map A.arrow = (g.stationaryOp A).arrow := rfl

lemma SiteTransformation.map_slotAt (g : SiteTransformation) (t : ∀ i, Site (L i)) (i) :
    g.move.map (slotAt t i) = slotAt (fun j => g.site (t j)) i :=
  (g.map_arrow (.var t i)).trans (congrArg StationaryOp.arrow (g.stationaryOp_var t i))

lemma LabelAction.term_stationaryOp (v : LabelAction g X Y) (A : StationaryOp t s) :
    v.term (A.term X) = (g.stationaryOp A).term Y :=
  v.pure ..

lemma LabelAction.closedTerm_join (v : LabelAction g X Y) (A : StationaryOp t s)
    (x : ∀ i, ClosedTerm X True (t i)) :
    v.closedTerm (A.join x) = (g.stationaryOp A).join (fun i => v.closedTerm (x i)) := by
  rw [StationaryOp.join, v.plug, v.term_stationaryOp]; rfl

lemma LabelAction.term_partialContext (v : LabelAction g X Y) (A : StationaryOp t s)
    (x : ∀ i, ClosedTerm X True (t i)) (i : A.dom) :
    v.term (A.partialContext x i) = (g.stationaryOp A).partialContext (fun i => v.closedTerm (x i))
      i := by
  have p := v.placementMap.partialSubstitution (A.term X) (fun j => x j) i
  change _ = (v.term (A.term X)).partialSubstitution (fun j => v.closedTerm (x j)) i at p
  rw [v.term_stationaryOp] at p
  exact p

section Cable

section
variable {J : SiteContexts ⥤ SiteContexts} (f : SystemMap r J S T) {d : SiteContexts}

abbrev mapOrOpposite (u : BundledGrassmannHom (S.dgFiber d)) :
    BundledGrassmannHom (T.dgFiber (J.obj d)) :=
  orientIso r (u.map (f.app d))

/-- True image, respecting variance. -/
abbrev imageHom (u : BundledGrassmannHom (S.dgFiber d)) :
    BundledGrassmannHom (T.dgFiber (J.obj d)) :=
  orientArrow r (u.map (f.app d))

abbrev imageVal (x : (S.dgFiber d).Obj) : (T.dgFiber (J.obj d)).Obj :=
  orientObj r ((f.app d).obj x)

lemma IsoFromTo.mapOrOpposite {x y} {u : BundledGrassmannHom (S.dgFiber d)} (p : IsoFromTo u x y) :
    IsoFromTo (mapOrOpposite f u) (imageVal f x) (imageVal f y) :=
  (p.run _).lit

lemma mapOrOpposite_one (x : (S.dgFiber d).Obj) :
    mapOrOpposite f (.one x) = .one (imageVal f x) := by
  rw [mapOrOpposite, BundledGrassmannHom.map_one, orientIso_one]

lemma mapOrOpposite_link {x y z} {a b : BundledGrassmannHom (S.dgFiber d)}
    (p : IsoFromTo a x y) (q : IsoFromTo b y z) :
    mapOrOpposite f (a.compTotal b) = (mapOrOpposite f a).compTotal (mapOrOpposite f b) := by
  rw [mapOrOpposite, BundledGrassmannHom.map_compTotal _ (p.meet q)]
  exact orientIso_compose _ (p.run _).invertible (q.run _).invertible ((p.run _).meet (q.run _))

end

variable (f : SystemMap r g.move S T)

lemma cast_slotVal (e : S.LiftedObject (inputContext t)) (i) :
    slotVal T (t := fun i => g.site (t i)) (f.castLiftedObject e) i =
      imageVal f (slotVal S e i) := by
  rw [slotVal, ← g.map_slotAt, ← f.cast_push, f.cast_objectVal]

lemma cast_slotHom (b : S.LiftedArrow (inputContext t)) (i) :
    slotHom T (t := fun i => g.site (t i)) (f.castLiftedArrow b) i =
      imageHom f (slotHom S b i) := by
  rw [slotHom, ← g.map_slotAt, f.cast_leg]

end Cable

structure EvaluationTransformation (q : OperationEvaluation E True)
    (r' : OperationEvaluation F True)
    (f : SystemMap r g.move S T) (v : LabelAction g X Y) where
  mark {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
    BundledGrassmannHom (categoryAt T (g.site s))
  isoFromTo {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x : ClosedTerm X True s}
      (h : x.HasFiniteFibers True) :
    IsoFromTo (mark x) (imageVal f (E.eval x)) (F.eval (v.closedTerm x))

  opIso {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
      {s : Site M} {t : ∀ i, Site (L i)}
      (A : StationaryOp t s) {x e u} (h : E.Up True x e u) :
    (mapOrOpposite f (q.opIso A x e u)).compTotal (mark (A.join x)) =
    r'.opIso (g.stationaryOp A) (fun i => v.closedTerm (x i)) (f.castLiftedObject e)
      (fun i => (mapOrOpposite f (u i)).compTotal (mark (x i)))

section View

variable (F)

def TermEvaluation.chooseOpposite (r : Bool) : Interpretation Y :=
  match r with
  | false => F.interpretation
  | true => F.interpretation.op

def TermEvaluation.chooseOppositeOp (r : Bool) (G : RestrictedTransport F.interpretation True) :
    RestrictedTransport (F.chooseOpposite r) True :=
  match r with
  | false => G
  | true => G.op

def TermEvaluation.chooseOppositeBundledHom (r : Bool) {a : Site M} (x y : ClosedTerm Y True a) :
    GrassmannH ((F.chooseOpposite r).complex x y) → BundledGrassmannHom (categoryAt T a) :=
  match r with
  | false => F.bundledHom x y
  | true => F.bundledHom y x

end View

variable {q : OperationEvaluation E True} {r' : OperationEvaluation F True}
  {f : SystemMap r g.move S T} {v : LabelAction g X Y}

namespace EvaluationTransformation

def Conjugates (m : EvaluationTransformation q r' f v)
    (R : RestrictedHomMap E.interpretation (F.chooseOpposite r) v.termMap True) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm X True s},
    x.HasFiniteFibers True → y.HasFiniteFibers True →
    ∀ z : GrassmannH (E.interpretation.complex x y),
      CommSquare (imageHom f (E.bundledHom x y z))
        (F.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y)
          (GrassmannH.map (R.map (x := x) (y := y)) z))
        (chooseDirection r (m.mark x) (m.mark y)) (chooseDirection r (m.mark y) (m.mark x))

lemma up (m : EvaluationTransformation q r' f v) {x e u} (h : E.Up True (t := t) x e u) :
    F.Up True (t := fun i => g.site (t i)) (fun i => v.closedTerm (x i)) (f.castLiftedObject e)
      (fun i => (mapOrOpposite f (u i)).compTotal (m.mark (x i))) where
  hasFiniteFibers i := v.hasFiniteFibers (h.hasFiniteFibers i)
  leg i := by
    rw [cast_slotVal]
    exact ((h.leg i).mapOrOpposite f).link (m.isoFromTo (h.hasFiniteFibers i))

def refl (q : OperationEvaluation E True) :
    EvaluationTransformation q q (SystemMap.refl _) (LabelAction.id X) where
  mark x := .one (E.eval x)
  isoFromTo h := IsoFromTo.one _
  opIso A x e u h := by
    change ((q.opIso A x e u).map (𝟙 _)).compTotal _ =
      q.opIso A x e (fun i => ((u i).map (𝟙 _)).compTotal (.one (E.eval (x i))))
    rw [BundledGrassmannHom.map_id, ← (q.isoFromTo A h).dst, BundledGrassmannHom.compTotal_one]
    congr 1
    funext i
    rw [BundledGrassmannHom.map_id, ← (h.leg i).dst, BundledGrassmannHom.compTotal_one]

end EvaluationTransformation

variable {U : SectionSystem.{w''} SiteContexts} {Z : Labels} {G : TermEvaluation U Z}
  {h : SiteTransformation} {l : Bool} {r'' : OperationEvaluation G True}
  {f' : SystemMap l h.move T U} {w : LabelAction h Y Z}

section Comp
variable {I J : SiteContexts ⥤ SiteContexts} (f : SystemMap r I S T) (f' : SystemMap l J T U)
  {d : SiteContexts}

lemma mapOrOpposite_comp {u : BundledGrassmannHom (S.dgFiber d)} (hu : Invertible u) :
    mapOrOpposite (f.comp f') u = mapOrOpposite f' (mapOrOpposite f u) :=
  orientIso_compVariance _ _ _ _ hu

lemma imageVal_comp (x : (S.dgFiber d).Obj) :
    imageVal (f.comp f') x = imageVal f' (imageVal f x) :=
  orientObj_compVariance ..

lemma imageHom_comp (u : BundledGrassmannHom (S.dgFiber d)) :
    imageHom (f.comp f') u = imageHom f' (imageHom f u) :=
  orientArrow_compVariance ..

end Comp

namespace EvaluationTransformation

private lemma comp_aux (m : EvaluationTransformation q r' f v)
    (n : EvaluationTransformation r' r'' f' w)
    {a : BundledGrassmannHom (categoryAt S s)} {z} {x : ClosedTerm X True s}
    (ha : IsoFromTo a z (E.eval x)) (hx : x.HasFiniteFibers True) :
    (mapOrOpposite (f.comp f') a).compTotal
      ((mapOrOpposite f' (m.mark x)).compTotal (n.mark (v.closedTerm x))) =
    (mapOrOpposite f' ((mapOrOpposite f a).compTotal (m.mark x))).compTotal
      (n.mark (v.closedTerm x)) := by
  rw [mapOrOpposite_comp _ _ ha.invertible, mapOrOpposite_link f' (ha.mapOrOpposite f)
      (m.isoFromTo hx)]
  exact (BundledGrassmannHom.assoc
    (((ha.mapOrOpposite f).mapOrOpposite f').meet ((m.isoFromTo hx).mapOrOpposite f'))
    (((m.isoFromTo hx).mapOrOpposite f').meet (n.isoFromTo (v.hasFiniteFibers hx)))).symm

def comp (m : EvaluationTransformation q r' f v) (n : EvaluationTransformation r' r'' f' w) :
    EvaluationTransformation q r'' (f.comp f') (v.compose w) where
  mark x := (mapOrOpposite f' (m.mark x)).compTotal (n.mark (v.closedTerm x))
  isoFromTo hx := by
    rw [imageVal_comp]
    exact ((m.isoFromTo hx).mapOrOpposite f').link (n.isoFromTo (v.hasFiniteFibers hx))
  opIso A x e u p := by
    rw [comp_aux _ _ (q.isoFromTo A p) (A.join_hasFiniteFibers p.hasFiniteFibers), m.opIso A p,
        v.closedTerm_join]
    erw [n.opIso _ (m.up p)]
    exact congrArg (r''.opIso _ _ _) (funext fun i =>
      (comp_aux m n (p.leg i) (p.hasFiniteFibers i)).symm)

end EvaluationTransformation

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

class EvaluationPrinciple : Prop where

  realize {S : SectionSystem.{w} SiteContexts} {X : Labels} (p : LabelAssignment S X) (E : TermEvaluation S X)
      (ε : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s), x.HasFiniteFibers True →
        EvaluationCertificate p x (E.eval x)) :
    ∃ (q : OperationEvaluation E True) (o : LabelCompatibility p E),
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) (h : x.HasFiniteFibers True),
      q.Recovers o (ε x h)

  restrictedTransport {S : SectionSystem.{w} SiteContexts} (h : FullyFaithfulFaces S) {X : Labels} {E : TermEvaluation S X}
      (q : OperationEvaluation E True) :
    ∃ D : RestrictedTransport E.interpretation True, q.Apt D

class ExtensionPrinciple : Prop where
  /-- Extend any comparison on atoms. -/
  extend {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
      {X Y : Labels} {E : TermEvaluation S X} {F : TermEvaluation T Y}
      (q : OperationEvaluation E True) (r' : OperationEvaluation F True)
      {g : SiteTransformation} {r : Bool} (f : SystemMap r g.move S T) (v : LabelAction g X Y)
      (i : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}, X s → BundledGrassmannHom (categoryAt T (g.site s)))
      (p : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s),
        IsoFromTo (i b) (imageVal f (E.eval (.atom X b)))
          (F.eval (.atom Y (v.label b)))) :

    ∃ m : EvaluationTransformation q r' f v,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s),
      m.mark (.atom X b) = i b

  action {S : SectionSystem.{w} SiteContexts} (h : FullyFaithfulFaces S)
      {T : SectionSystem.{w'} SiteContexts}
      {X Y : Labels} {E : TermEvaluation S X} {F : TermEvaluation T Y}
      {q : OperationEvaluation E True} {r' : OperationEvaluation F True}
      {D : RestrictedTransport E.interpretation True} {G : RestrictedTransport F.interpretation True}
      (a : q.Apt D) (b : r'.Apt G)
      {g : SiteTransformation} {r : Bool} {f : SystemMap r g.move S T} {v : LabelAction g X Y}
      (m : EvaluationTransformation q r' f v)
      (R : RestrictedHomMap E.interpretation (F.chooseOpposite r) v.termMap True) (c : m.Conjugates R) :
    PreservesRestrictedTransport R D (F.chooseOppositeOp r G)

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
    {E : TermEvaluation S X} {F : TermEvaluation T Y}

lemma exists_up (E : TermEvaluation S X)
    (x : ∀ i, ClosedTerm X True (t i)) (h : ∀ i, (x i).HasFiniteFibers d) :
    ∃ e u, E.Up d x e u := by
  obtain ⟨e, k⟩ := enter S t (fun i => E.eval (x i))
  exact ⟨e, fun i => .one (E.eval (x i)), h, fun i => by rw [k];exact IsoFromTo.one _⟩

lemma FiniteLabels.line_hasFiniteFibers (r : FiniteLabels X) (i) :
    (r.line i).HasFiniteFibers True :=
  Term.HasFiniteFibers.atom _

lemma has_movingPresentation (E : TermEvaluation S X) (s : SiteFamily P)
    {x : ∀ p, ClosedTerm X True (s.s p)} (pp : TermPlot x) (h : ∀ p, (x p).HasFiniteFibers True) :
    Nonempty (MovingPresentation E s x) := by
  obtain ⟨r, A, _, k⟩ := exists_presentation (s := s) pp h
  obtain ⟨e, u, p⟩ := exists_up E r.line r.line_hasFiniteFibers
  exact ⟨r, A, k, e, u, p⟩

lemma has_evaluationCertificate (p : LabelAssignment S X)
    (x : ClosedTerm X True s) (h : x.HasFiniteFibers True) :
    ∃ z, Nonempty (EvaluationCertificate p x z) := by
  obtain ⟨r, A, _, k⟩ := spell h
  let L := fun i => p.admitLabel (r.name i)
  obtain ⟨e, t⟩ := enter S r.site L
  exact ⟨_,⟨r,A,k,e,fun i => .one (L i),fun i => by rw [t];exact IsoFromTo.one _,
    _, IsoFromTo.one _⟩⟩

variable {g : SiteTransformation} {r : Bool}
    {q : OperationEvaluation E True} {r' : OperationEvaluation F True}
    {f : SystemMap r g.move S T} {v : LabelAction g X Y}

lemma EvaluationTransformation.agree (a b : EvaluationTransformation q r' f v)
    (atom : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
      a.mark (.atom X x) = b.mark (.atom X x))
    {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
    a.mark x = b.mark x := by
  obtain ⟨d, A, _, rfl⟩ := spell h
  obtain ⟨e, u, p⟩ := exists_up E d.line d.line_hasFiniteFibers
  have m := (q.isoFromTo A p).mapOrOpposite f
  apply m.invertible.solve_left _ _ (m.meet (a.isoFromTo h)) (m.meet (b.isoFromTo h))
  rw [a.opIso A p, b.opIso A p]
  exact congrArg (r'.opIso _ _ _) (funext fun i =>
    congrArg (BundledGrassmannHom.compTotal _) (atom _))

end

end OAI.Geometry.Skein.WeightedTangle.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Geometry.Skein.WeightedTangle.Realization

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def emptyMap {J K : Cochain} : Morita.CohomologyMap J K :=
  ⟨0, fun _ _ _ => Morita.Homogeneous.zero⟩

section

def starOne (C : Interpretation X) (x : ClosedTerm X True s) : GrassmannH (C.complex x x) :=
  GrassmannH.pure (C.one x)

def starMul (C : Interpretation X) (x y z : ClosedTerm X True s)
    (a : GrassmannH (C.complex y z)) (b : GrassmannH (C.complex x y)) :
    GrassmannH (C.complex x z) :=
  GrassmannH.mul (A := (C.category s).underlying) a b

variable (C : Interpretation X) (D : Interpretation Y) {t : Site N}

lemma fold_one (x : ClosedTerm X True s) (y : ClosedTerm Y True t)
    (m : Morita.CohomologyMap (C.complex x x) (D.complex y y))
    (h : GrassmannH.map m (starOne C x) = starOne D y) :
    m (C.one x) = D.one y := by
  unfold starOne at h
  rw [GrassmannH.map_pure] at h
  have k := congrArg (Grassmann.coeff ∅) h
  rwa [GrassmannH.coeff_pure_zero (m.map_degree (Morita.IndexedCategory.one_degree ..)),
      GrassmannH.coeff_pure_zero (Morita.IndexedCategory.one_degree ..)] at k

lemma fold_mul
    (x y z : ClosedTerm X True s) (x' y' z' : ClosedTerm Y True t)
    (f : Morita.CohomologyMap (C.complex y z) (D.complex y' z')) (g : Morita.CohomologyMap
        (C.complex x y) (D.complex x' y'))
    (k : Morita.CohomologyMap (C.complex x z) (D.complex x' z'))
    (h : ∀ a b, GrassmannH.map k (starMul C x y z a b) =
      starMul D x' y' z' (GrassmannH.map f a) (GrassmannH.map g b)) :
    ∀ u v, k (u ⋄ v) = f u ⋄ g v := by
  unfold starMul GrassmannH.mul at h
  simp only [GrassmannH.post_bi] at h
  exact (Grassmann.pair_naturality_iff ((C.category s).underlying.compPair ..).H
      ((D.category t).underlying.compPair ..).H
    (GrassmannH.on f) (GrassmannH.on g) (GrassmannH.on k)).mp h

end

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}

namespace TermEvaluation
variable (E : TermEvaluation S X) (x y z : ClosedTerm X True s) (r : Bool)

lemma bundledHom_inj : Injective (E.bundledHom x y) :=
  BundledGrassmannHom.put_injective

lemma bundledHom_one :
    E.bundledHom x x (starOne E.interpretation x) = .one (E.eval x) :=
  rfl

lemma bundledHom_mul (a b) :
    E.bundledHom x z (starMul E.interpretation x y z a b) = (E.bundledHom x y b).compTotal
      (E.bundledHom y z a) :=
  (BundledGrassmannHom.put_compTotal ..).symm

lemma coefficientwise : InducedByHomology (E.bundledHom x y) :=
  ⟨_, _, .id _, fun a => (congrArg (E.bundledHom x y) (GrassmannH.map_id a)).symm⟩

lemma chooseOpposite_inj : Injective (E.chooseOppositeBundledHom r x y) := by
  cases r
  · exact E.bundledHom_inj x y
  · exact E.bundledHom_inj y x

lemma chooseOpposite_one :
    E.chooseOppositeBundledHom r x x (starOne (E.chooseOpposite r) x) = .one (E.eval x) := by
  cases r <;> rfl

lemma chooseOpposite_mul (a b) :
    E.chooseOppositeBundledHom r x z (starMul (E.chooseOpposite r) x y z a b) =
      (chooseDirection r (E.chooseOppositeBundledHom r x y b)
          (E.chooseOppositeBundledHom r y z a)).compTotal
        (chooseDirection r (E.chooseOppositeBundledHom r y z a)
            (E.chooseOppositeBundledHom r x y b)) := by
  cases r
  · exact E.bundledHom_mul x y z a b
  · exact (congrArg (E.bundledHom z x) (GrassmannH.op_mul (A := (categoryAt S s).bundled.underlying)
          b a)).trans
      (E.bundledHom_mul z y x b a)

lemma to_chooseOpposite {K : Cochain} {γ : GrassmannH K → BundledGrassmannHom (categoryAt S s)}
    (h : InducedByHomology γ)
    (l : (γ 0).src = chooseDirection r (E.eval x) (E.eval y))
    (d : (γ 0).dst = chooseDirection r (E.eval y) (E.eval x)) :
    ∃ m : Morita.CohomologyMap K ((E.chooseOpposite r).complex x y), ∀ a, γ a =
      E.chooseOppositeBundledHom r x y (GrassmannH.map m a) := by
  cases r <;> exact h.at_endpoints l d

end TermEvaluation

end Geometry.Skein.WeightedTangle.Realization

namespace CategoryTheory.DG.CoherentSections.InducedByHomology

open _root_.CategoryTheory BarGluing OAI.Geometry.Skein.WeightedTangle.Realization
  OAI.Algebra.BigradedComplex BigradedDG

variable {A : DG.DGCat} {K : Cochain} {a b : BundledGrassmannHom A}
  {u v : GrassmannH K → BundledGrassmannHom A}

lemma bottom (h : InducedByHomology u) (g : ∀ i, CommSquare (u i) (v i) a b)
    (l : Invertible a) (r : Invertible b) :
    InducedByHomology v := by
  rw [funext fun i => (g i).bottom_formula l]
  exact (h.compose r.homogeneous (fun i => (g i).topRight.symm)).prefix_compose
    l.of_inverseOrSelf.homogeneous
    (fun i => l.partner.at_src.trans (g i).topLeft)

lemma top (h : InducedByHomology v) (g : ∀ i, CommSquare (u i) (v i) a b)
    (l : Invertible a) (r : Invertible b) :
    InducedByHomology u :=
  h.bottom (fun i => (g i).reverseVertical l r) l.of_inverseOrSelf r.of_inverseOrSelf

lemma orientArrow (r : Bool) {u : GrassmannH K → BundledGrassmannHom ((variance r).obj A)}
    (h : InducedByHomology u) :
    InducedByHomology (fun i => CoherentSections.orientArrow r (u i)) := by
  cases r
  · exact h
  · obtain ⟨x, y, k, e⟩ := h
    refine ⟨y, x, k, fun i => ?_⟩
    exact congrArg (CoherentSections.orientArrow true) (e i)

end CategoryTheory.DG.CoherentSections.InducedByHomology
universe w w'

namespace Geometry.Skein.WeightedTangle.Realization

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {r : Bool} {g : SiteTransformation}

section
variable {J : SiteContexts ⥤ SiteContexts} (f : SystemMap r J S T) {d : SiteContexts}

lemma imageHom_one (x : (S.dgFiber d).Obj) :
    imageHom f (.one x) = .one (imageVal f x) := by
  rw [imageHom, BundledGrassmannHom.map_one, orientArrow_one]

lemma imageHom_compTotal {u v : BundledGrassmannHom (S.dgFiber d)} (e : u.dst = v.src) :
    imageHom f (u.compTotal v) =
      (chooseDirection r (imageHom f u) (imageHom f v)).compTotal
        (chooseDirection r (imageHom f v) (imageHom f u)) := by
  rw [imageHom, BundledGrassmannHom.map_compTotal _ e, orientArrow_compose _ (congrArg _ e)]
  cases r <;> rfl

lemma imageHom_src (u : BundledGrassmannHom (S.dgFiber d)) :
    (imageHom f u).src = chooseDirection r (imageVal f u.src) (imageVal f u.dst) := by
  cases r <;> rfl

lemma imageHom_dst (u : BundledGrassmannHom (S.dgFiber d)) :
    (imageHom f u).dst = chooseDirection r (imageVal f u.dst) (imageVal f u.src) := by
  cases r <;> rfl

end

lemma IsoFromTo.facing {A : DGCat} (r : Bool) {x y x' y' : A.Obj} {u v : BundledGrassmannHom A}
    (h : IsoFromTo u x y) (k : IsoFromTo v x' y') :
    IsoFromTo (chooseDirection r u v) (chooseDirection r x x') (chooseDirection r y y') := by
  cases r
  · exact h
  · exact k

namespace EvaluationTransformation
variable {q : OperationEvaluation E True} {r' : OperationEvaluation F True}
  {f : SystemMap r g.move S T} {v : LabelAction g X Y}
  (m : EvaluationTransformation q r' f v)

private lemma rollable (x y : ClosedTerm X True s) :
    ∃ k : CategoryTheory.BigradedDG.Morita.CohomologyMap (E.interpretation.complex x y)
      ((F.chooseOpposite r).complex (v.closedTerm x) (v.closedTerm y)),
    x.HasFiniteFibers True → y.HasFiniteFibers True → ∀ a,
      CommSquare (imageHom f (E.bundledHom x y a))
        (F.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) (GrassmannH.map k a))
        (chooseDirection r (m.mark x) (m.mark y)) (chooseDirection r (m.mark y) (m.mark x)) := by
  by_cases hx : x.HasFiniteFibers True
  swap
  · exact ⟨emptyMap, fun h => (hx h).elim⟩
  by_cases hy : y.HasFiniteFibers True
  swap
  · exact ⟨emptyMap, fun _ k => (hy k).elim⟩
  have l := (m.isoFromTo hx).facing r (m.isoFromTo hy)
  have d := (m.isoFromTo hy).facing r (m.isoFromTo hx)
  choose b h using (fun a => CommSquare.fill_bottom l.invertible
    (l.src.trans (imageHom_src f (E.bundledHom x y a)).symm)
    (d.src.trans (imageHom_dst f (E.bundledHom x y a)).symm))
  have heard : InducedByHomology b :=
    (((E.coefficientwise x y).pushforward _).orientArrow r).bottom h l.invertible d.invertible
  obtain ⟨k, e⟩ := F.to_chooseOpposite (v.closedTerm x) (v.closedTerm y) r heard
    ((h 0).bottomLeft.symm.trans l.dst) ((h 0).bottomRight.symm.trans d.dst)
  exact ⟨k, fun _ _ a => e a ▸ h a⟩

lemma has_conjugate :
    ∃ R : RestrictedHomMap E.interpretation (F.chooseOpposite r) v.termMap True,
      m.Conjugates R := by
  choose k sq using (fun {M : Manifold.Collars.CollaredPiece 2} {s : Site M} => m.rollable (s := s))
  refine ⟨⟨fun {_ _ x y} => k x y, ?_, ?_⟩,
    fun {_ _ x y} hx hy => sq x y hx hy⟩
  · intro M s x hx
    refine fold_one E.interpretation (F.chooseOpposite r) x (v.closedTerm x) (k x x)
      (F.chooseOpposite_inj _ _ _ ?_)
    have h := (m.isoFromTo hx).facing r (m.isoFromTo hx)
    apply (sq x x hx hx _).unique_bottom _ h.invertible
    rw [E.bundledHom_one, imageHom_one, F.chooseOpposite_one]
    cases r <;> exact (m.isoFromTo hx).src ▸ (m.isoFromTo hx).dst ▸ CommSquare.identity _
  · intro M s x y z a b hx hy hz
    refine fold_mul E.interpretation (F.chooseOpposite r) x y z (v.closedTerm x) (v.closedTerm y)
      (v.closedTerm z)
      (k y z) (k x y) (k x z) ?_ a b
    intro α β
    apply F.chooseOpposite_inj _ _ r
    refine (sq x z hx hz _).unique_bottom ?_ ((m.isoFromTo hx).facing r (m.isoFromTo hz)).invertible
    rw [E.bundledHom_mul, imageHom_compTotal f rfl, F.chooseOpposite_mul]
    cases r
    · exact (sq x y hx hy β).chain (sq y z hy hz α)
    · exact (sq y z hy hz α).chain (sq x y hx hy β)

end EvaluationTransformation
end Geometry.Skein.WeightedTangle.Realization

end

end OAI
