import OAI.CategoryTheory.DG.MarkedFamily
import OAI.Geometry.Skein.CupDescent.PointedCospans

/-!
Restriction compares the spaced and unspaced diagrams of a cup pairing. The two comparison maps
agree after pulling back the span of labels.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.DiagramMarks
open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK
universe u

variable {J : Type} [SmallCategory J] [HasProjections J] {M : Type u} {x : M → J}
    {P Q R : DiagramMarks x}

def strict (f : P.base ⟶ Q.base) (w : WeakEq f)
    (e : ∀ m, (f.app (x m)).obj (P.mark m) = Q.mark m) :
    P ⟶ Q :=
  ⟨f, w, fun _ => 1, fun m => ArrowUnit.representsIso_one.mpr (e m)⟩

theorem strict_comp {f : P.base ⟶ Q.base} {g : Q.base ⟶ R.base} {k}
    (h : f ≫ g = k)
    (w w' w'' e e' e'') :
    (strict f w e : P ⟶ Q) ≫ (strict g w' e' : Q ⟶ R) =
      strict k w'' e'' := by
  refine MarkedFamily.hom_ext h (fun i => ?_)
  simp [strict]

abbrev path (f : P ⟶ Q) : Ho.of P ≅ Ho.of Q := (MarkedFamily.weakEq f).isoHo

end CategoryTheory.DG.DiagramMarks

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

structure CupData (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) where
  M : Type u
  i : M → I
  s : ∀ m, OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h (Y (i m)))

abbrev SpacedDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  SplitDiagram (SpacedLabels h Y) DGCat

abbrev UnspacedDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  SplitDiagram (UnspacedLabels h Y) DGCat

namespace CupData

variable (S : CupData h Y)

abbrev cospan (m) := PointedCospan.cospan Y (S.i m) (S.s m)

abbrev positiveObj (m) := PointedCospan.positiveObj Y (S.i m) (S.s m)

abbrev cuts (m) := PointedCospan.cuts Y (S.i m) (S.s m)

abbrev SpacedObjects (X : SpacedDiagram h Y) := ∀ m, (X.obj (S.cospan m).src).Obj

variable {S} {X X' X'' : SpacedDiagram h Y} {a : S.SpacedObjects X} {b : S.SpacedObjects X'}
  {c : S.SpacedObjects X''}

def pos (a : S.SpacedObjects X) : DiagramMarks S.positiveObj :=
  ⟨X, fun m => ((X.split (S.cuts m)).obj (a m)).1⟩

def neg (a : S.SpacedObjects X) : DiagramMarks S.positiveObj :=
  ⟨(spacedLabelsRS h Y).oppositePull.obj X, fun m => ((X.split (S.cuts m)).obj (a m)).2⟩

abbrev LocalizedMap (a : S.SpacedObjects X) := DerivedHom (neg a) (pos a)

abbrev PointedHoms (a : S.SpacedObjects X) := ∀ m, ((S.cospan m).evalDiagram X).PointedHom (a m)

@[ext] structure MarkedComparison (a : S.SpacedObjects X) where
  pointedHoms : PointedHoms a
  localizedMap : LocalizedMap a

def post (f : X ⟶ X') (a : S.SpacedObjects X) : S.SpacedObjects X' :=
  fun m => (f.app _).obj (a m)

structure MarkedEquivalence (a : S.SpacedObjects X) (b : S.SpacedObjects X') (f : X ⟶ X') :
    Prop where
  we : WeakEq f
  hit (m) : (f.app _).obj (a m) = b m

namespace MarkedEquivalence

variable {f : X ⟶ X'} {g : X' ⟶ X''}
    (p : MarkedEquivalence a b f) (q : MarkedEquivalence b c g)

theorem posted (a : S.SpacedObjects X) (w : WeakEq f) : MarkedEquivalence a (post f a) f :=
  ⟨w, fun _ => rfl⟩

theorem comp (p : MarkedEquivalence a b f) (q : MarkedEquivalence b c g) :
    MarkedEquivalence a c (f ≫ g) :=
  ⟨p.we.comp q.we, fun m => (congrArg (g.app _).obj (p.hit m)).trans (q.hit m)⟩

include p

theorem hit_pos (m) :
    (f.app _).obj ((pos a).mark m) = (pos b).mark m :=
  congrArg Prod.fst ((DGCat.obj_congr (f.split (S.cuts m)).symm (a m)).trans
    (congrArg (X'.split (S.cuts m)).obj (p.hit m)))

theorem hit_neg (m) :
    (f.app ((reflectSpaced h Y).obj (S.positiveObj m))).obj ((neg a).mark m) = (neg b).mark m :=
  congrArg Prod.snd ((DGCat.obj_congr (f.split (S.cuts m)).symm (a m)).trans
    (congrArg (X'.split (S.cuts m)).obj (p.hit m)))

def positiveMap : pos a ⟶ pos b :=
  DiagramMarks.strict f p.we p.hit_pos

def negativeMap : neg a ⟶ neg b :=
  DiagramMarks.strict ((spacedLabelsRS h Y).oppositePull.map f)
    ((spacedLabelsRS h Y).homotopical_oppositePull p.we) p.hit_neg

theorem positiveMap_comp : (p.comp q).positiveMap = p.positiveMap ≫ q.positiveMap :=
  (DiagramMarks.strict_comp (Q := pos b) rfl ..).symm

theorem negativeMap_comp : (p.comp q).negativeMap = p.negativeMap ≫ q.negativeMap :=
  (DiagramMarks.strict_comp ((spacedLabelsRS h Y).oppositePull.map_comp f g).symm ..).symm

/-- Transport the data forward. -/
def send (A : MarkedComparison a) : MarkedComparison b where
  pointedHoms m := ((S.cospan m).map f).send (p.hit m) (A.pointedHoms m)
  localizedMap := (DiagramMarks.path p.negativeMap).inv ≫ A.localizedMap ≫ ho p.positiveMap

theorem localizedMap_eq (A : MarkedComparison a) :
    ho p.negativeMap ≫ (p.send A).localizedMap = A.localizedMap ≫ ho p.positiveMap :=
  (DiagramMarks.path p.negativeMap).hom_inv_id_assoc _

theorem sends {A : MarkedComparison a} {B : MarkedComparison b}
    (smoke : ∀ m, ((S.cospan m).map f).send (p.hit m) (A.pointedHoms m) = B.pointedHoms m)
    (rate : ho p.negativeMap ≫ B.localizedMap = A.localizedMap ≫ ho p.positiveMap) :
    p.send A = B := by
  have := (MarkedFamily.weakEq p.negativeMap).isIso
  exact MarkedComparison.ext (funext smoke)
    ((cancel_epi (ho p.negativeMap)).mp ((p.localizedMap_eq A).trans rate.symm))

theorem bijective : Function.Bijective p.send := by
  have h (m) := (((S.cospan m).map f).send_bijective ((p.we _).1) (p.hit m))
  have := (MarkedFamily.weakEq p.positiveMap).isIso
  constructor
  · intro A A' e
    refine MarkedComparison.ext (funext fun m => (h m).1 ?_) ?_
    · exact congrArg (fun F => F.pointedHoms m) e
    · rw [← cancel_mono (ho p.positiveMap), ← p.localizedMap_eq, ← p.localizedMap_eq, e]
  · intro B
    choose k hk using fun m => (h m).2 (B.pointedHoms m)
    exact ⟨⟨k, (ho p.negativeMap ≫ B.localizedMap) ≫ (DiagramMarks.path p.positiveMap).inv⟩,
        p.sends hk
      (by
         dsimp only; rw [assoc _ (DiagramMarks.path p.positiveMap).inv]
         change _ = _ ≫ (DiagramMarks.path p.positiveMap).inv ≫
           (DiagramMarks.path p.positiveMap).hom
         rw [Iso.inv_hom_id, comp_id])⟩

def recv : MarkedComparison b → MarkedComparison a :=
  (Equiv.ofBijective _ p.bijective).symm

theorem send_recv (B : MarkedComparison b) : p.send (p.recv B) = B :=
  (Equiv.ofBijective _ p.bijective).apply_symm_apply B

theorem send_comp (A : MarkedComparison a) : (p.comp q).send A = q.send (p.send A) := by
  apply sends
  · intro m
    exact (PointedTarget.Map.send_comp ((S.cospan m).map f) ((S.cospan m).map g)
      (p.hit m) (q.hit m) _).symm
  · rw [negativeMap_comp p q, positiveMap_comp p q, ho_comp, ho_comp, assoc, q.localizedMap_eq,
        ← assoc, p.localizedMap_eq, assoc]

theorem send_congr {k} (q : MarkedEquivalence a b k) (e : f = k) (A : MarkedComparison a) :
    p.send A = q.send A := by cases e; rfl

theorem square {Z} {d : S.SpacedObjects Z} {g' : Z ⟶ X''} {f' : X ⟶ Z}
    (p' : MarkedEquivalence a d f') (q' : MarkedEquivalence d c g')
    (e : f ≫ g = f' ≫ g') (A : MarkedComparison a) :
    q.send (p.send A) = q'.send (p'.send A) := by
  rw [← send_comp, ← send_comp]
  exact send_congr _ _ e A

end MarkedEquivalence
end CupData
end Geometry.Skein.CupDescent

end

end OAI

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.RightRoof
open _root_.CategoryTheory Category
universe u v

variable {C : Type u} [Category.{v} C] [Relative C] {A B A' B' : C}

theorem square (c : RightRoof A B) (c' : RightRoof A' B')
    (l : A ⟶ A') (r : B ⟶ B') (t : c.tip ⟶ c'.tip)
    (hl : l ≫ c'.left = c.left ≫ t) (hr : r ≫ c'.right = c.right ≫ t) :
    ho l ≫ c'.toHomotopy = c.toHomotopy ≫ ho r := by
  have := c'.weakEq.isIso
  rw [← cancel_mono (ho c'.right), assoc, c'.triangle, assoc,
    ←ho_comp, ←ho_comp, hl, hr, ho_comp, ho_comp, c.triangle_assoc]

end CategoryTheory.DG.RightRoof

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

abbrev pullSpacing : UnspacedDiagram h Y ⥤ SpacedDiagram h Y :=
  (forgetSpacingS h Y).pull DGCat

theorem derives_pullSpacing : Homotopical (pullSpacing (h := h) (Y := Y)) :=
  (forgetSpacingS h Y).homotopical_pull DGCat

namespace CupData

variable {S : CupData h Y} {X X' : UnspacedDiagram h Y}

abbrev UnspacedObjects (S : CupData h Y) (X : UnspacedDiagram h Y) :=
  S.SpacedObjects (pullSpacing.obj X)

variable {a : S.UnspacedObjects X} {b : S.UnspacedObjects X'}

abbrev field (S : CupData h Y) :=
  (forgetSpacing h Y).obj ∘ S.positiveObj

abbrev restrictMarked (S : CupData h Y) : DiagramMarks S.field ⥤ DiagramMarks S.positiveObj :=
  DiagramMarks.restrict (forgetSpacingS h Y) S.positiveObj

def positiveUnspaced (a : S.UnspacedObjects X) : DiagramMarks S.field :=
  ⟨X, (pos a).mark⟩

def negativeUnspaced (a : S.UnspacedObjects X) : DiagramMarks S.field :=
  ⟨(unspacedLabelsRS h Y).oppositePull.obj X, (neg a).mark⟩

abbrev UnspacedMap (a : S.UnspacedObjects X) := DerivedHom (negativeUnspaced a) (positiveUnspaced a)

def restrictionIso (a : S.UnspacedObjects X) :
    neg a ⟶ S.restrictMarked.obj (negativeUnspaced a) :=
  DiagramMarks.strict
    (SplitDiagram.castHom ((spacedLabelsRS h Y).oppositePull_comm (unspacedLabelsRS h Y)
          (forgetSpacingS h Y) (forgetSpacingR h Y) X))
    (WeakEq.iso _) (fun _ => rfl)

def restrictMap (a : S.UnspacedObjects X) (d : UnspacedMap a) : LocalizedMap a :=
  ho (restrictionIso a) ≫ (DiagramMarks.homotopical S.restrictMarked).map d

theorem restrictMap_bijective (a : S.UnspacedObjects X)
    (h : Function.Bijective (fun d : UnspacedMap a => (DiagramMarks.homotopical
            S.restrictMarked).map d)) :
    Function.Bijective (restrictMap a) :=
  have := (MarkedFamily.weakEq (restrictionIso a)).isIso
  ⟨fun _ _ e => h.1 ((cancel_epi _).mp e), fun v => by
    obtain ⟨d, e⟩ := h.2 (inv (ho (restrictionIso a)) ≫ v)
    exact ⟨d, by dsimp only at e; unfold restrictMap; erw [e, IsIso.hom_inv_id_assoc]⟩⟩

abbrev RepresentingSpan (a : S.UnspacedObjects X) :=
  RightRoof (negativeUnspaced a) (positiveUnspaced a)

def pullSpan (r : RepresentingSpan a) : RightRoof (neg a) (pos a) :=
  (r.send (DiagramMarks.homotopical S.restrictMarked)).pre (restrictionIso a)

theorem read_pullSpan (r : RepresentingSpan a) :
    (pullSpan r).toHomotopy = restrictMap a r.toHomotopy := by
  unfold pullSpan; rw [RightRoof.toHomotopy_pre, RightRoof.toHomotopy_send]; rfl

structure UnspacedEquivalence (a : S.UnspacedObjects X) (b : S.UnspacedObjects X') (f : X ⟶ X') :
    Prop where
  we : WeakEq f
  hit (m) : (f.app _).obj (a m) = b m

namespace UnspacedEquivalence

variable {f : X ⟶ X'} (p : UnspacedEquivalence a b f)

include p

theorem markedEquivalence : MarkedEquivalence a b (pullSpacing.map f) :=
  ⟨derives_pullSpacing p.we, p.hit⟩

def positiveMap : positiveUnspaced a ⟶ positiveUnspaced b :=
  DiagramMarks.strict f p.we p.markedEquivalence.hit_pos

def negativeMap : negativeUnspaced a ⟶ negativeUnspaced b :=
  DiagramMarks.strict ((unspacedLabelsRS h Y).oppositePull.map f)
    ((unspacedLabelsRS h Y).homotopical_oppositePull p.we)
    p.markedEquivalence.hit_neg

theorem restrictionIso_negativeMap :
    restrictionIso a ≫ S.restrictMarked.map p.negativeMap = p.markedEquivalence.negativeMap ≫
      restrictionIso b := by
  refine MarkedFamily.hom_ext rfl (fun m => ?_)
  rw [MarkedFamily.comp_arrowUnit, MarkedFamily.comp_arrowUnit]
  change (_ : _ →* _) 1 * 1 = (_ : _ →* _) 1 * 1
  rw [map_one, map_one]

def pullSpan (r : RepresentingSpan b) : RepresentingSpan a :=
  ⟨r.tip, p.negativeMap ≫ r.left, p.positiveMap ≫ r.right, MarkedFamily.weakEq _⟩

theorem color_pullSpan (r : RepresentingSpan b) (m) :
    MarkedFamily.roofComponent (p.pullSpan r) m = MarkedFamily.roofComponent r m := by
  unfold MarkedFamily.roofComponent
  simp [UnspacedEquivalence.pullSpan, negativeMap, positiveMap, DiagramMarks.strict]

theorem restrictMap_pullSpan (r : RepresentingSpan b) :
    ho p.markedEquivalence.negativeMap ≫ restrictMap b r.toHomotopy =
      restrictMap a (p.pullSpan r).toHomotopy ≫ ho p.markedEquivalence.positiveMap := by
  rw [← read_pullSpan, ← read_pullSpan]
  refine RightRoof.square _ _ _ _ (𝟙 (S.restrictMarked.obj r.tip)) ?_ ?_
  · erw [comp_id]
    change p.markedEquivalence.negativeMap ≫ restrictionIso b ≫ S.restrictMarked.map r.left =
      restrictionIso a ≫ S.restrictMarked.map (p.negativeMap ≫ r.left)
    rw [Functor.map_comp, ←assoc, ←p.restrictionIso_negativeMap, assoc]
  · erw [comp_id]
    exact (S.restrictMarked.map_comp p.positiveMap r.right).symm

theorem restrictMap_pullSpan_agrees (r : RepresentingSpan b) (A : MarkedComparison a)
    (e : restrictMap b r.toHomotopy = (p.markedEquivalence.send A).localizedMap) :
    restrictMap a (p.pullSpan r).toHomotopy = A.localizedMap := by
  have := (MarkedFamily.weakEq p.markedEquivalence.positiveMap).isIso
  rw [← cancel_mono (ho p.markedEquivalence.positiveMap), ← p.restrictMap_pullSpan, e,
      p.markedEquivalence.localizedMap_eq]

end UnspacedEquivalence
end CupData
end Geometry.Skein.CupDescent

end

end OAI
