import OAI.CategoryTheory.DG.UnaryAction
import OAI.Geometry.Skein.Collar.UnaryPlacement
import OAI.Geometry.Skein.SeamAction.MarkingTransport

/-!
Reflection of a cylinder or a boundary piece gives an invertible change of collar coordinates.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

namespace CategoryTheory.DG.UnaryTerm

variable {C : Type*} [SubstitutionSystem C] {n : ℕ}

def Invertible {a b : C} (p : UnaryTerm a b) : Prop :=
  ∃ q, p.comp q = refl a ∧ q.comp p = refl b

theorem iso_packedMap {a b : Fin n → C} (p : ∀ i, UnaryTerm (a i) (b i))
    (h : ∀ i, (p i).Invertible) :
    IsIso (packedMap n p) := by
  choose q l r using h
  exact ⟨packedMap n q, by simp only [← packedMap_comp,l,packedMap_refl],
    by simp only [← packedMap_comp,r,packedMap_refl]⟩

theorem iso_mapOfEq {a b : Fin n → C} (p : ∀ i, UnaryTerm (a i) (b i))
    (h : ∀ i, (p i).Invertible) {x y} (u v) :
    IsIso (mapOfEq (x := x) (y := y) p u v) := by
  cases u
  cases v
  choose q l r using h
  rw [mapOfEq_plain]
  exact ⟨componentwise q, by simp only [← componentwise_comp,l]; exact componentwise_refl ⟨n,a⟩,
    by simp only [← componentwise_comp,r]; exact componentwise_refl ⟨n,b⟩⟩

theorem Natural.iso_natTrans
    {D : Type*} [SubstitutionSystem D]
    {F G : TermContext C ⥤ TermContext D}
    {p q : C → D}
    {r : SubstitutionMap p} {s : SubstitutionMap q} {f : ∀ a, UnaryTerm (p a) (q a)}
    (h : Natural r s f) (t : ∀ a, (f a).Invertible)
    (A : F = r.raw) (B : G = s.raw) (x) :
    IsIso ((h.natTrans A B).app x) :=
  iso_mapOfEq _ (fun i => t (x.color i)) (by rw [A];rfl) (by rw [B];rfl)

end CategoryTheory.DG.UnaryTerm

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.CategoryTheory.DG

namespace Geometry.Skein.Collar

variable {h h' : PhaseMode} {a b : BoundaryColor h}

namespace UnaryEmbedding

def Invertible (p : UnaryEmbedding a b) : Prop := ∃ q, p.seq q = refl a ∧ q.seq p = refl b

theorem Invertible.pin {p : UnaryEmbedding a b} (h : p.Invertible) : p.classArrow.Invertible := by
  obtain ⟨q, l, r⟩ := h
  exact ⟨q.classArrow, by rw [← pin_seq, l, pin_refl], by rw [← pin_seq, r, pin_refl]⟩

end UnaryEmbedding

namespace PhaseChange

def unaryEmbedding (s : PhaseChange h h') (p : UnaryEmbedding a b) :
    UnaryEmbedding (s.color a) (s.color b) := match s with
  | minus => p.minus
  | forget => p.forget

theorem map_pin (s : PhaseChange h h') (p : UnaryEmbedding a b) :
    p.classArrow.map s.erased = (s.unaryEmbedding p).classArrow := by
  apply UnaryTerm.ext
  cases s <;> exact placementClass_placement _ _

theorem map_tooth (s : PhaseChange h h') (p : UnaryEmbedding a b) :
    p.geometricArrow.map s.geometricColor = (s.unaryEmbedding p).geometricArrow := by
  apply UnaryTerm.ext
  cases s <;> exact expression_placement _ _

end PhaseChange

namespace UnaryEmbedding

theorem minus_line (p : UnaryEmbedding a b) :
    (Collar.minus h).functor.map p.classArrow.singletonMap = p.minus.classArrow.singletonMap := by
  rw [UnaryTerm.singletonMap_map]
  exact congrArg UnaryTerm.singletonMap (PhaseChange.minus.map_pin p)

theorem line_square {c d : BoundaryColor h}
    (p : UnaryEmbedding a b) (q : UnaryEmbedding b c)
    (u : UnaryEmbedding a d) (v : UnaryEmbedding d c)
    (e : p.seq q = u.seq v) :
    p.classArrow.singletonMap ≫ q.classArrow.singletonMap = u.classArrow.singletonMap ≫
      v.classArrow.singletonMap := by
  rw [← UnaryTerm.singletonMap_comp, ← UnaryTerm.singletonMap_comp, ← pin_seq, ← pin_seq, e]

end UnaryEmbedding
end Geometry.Skein.Collar

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}

theorem cylinderFlip_twoWay (p q : SurfacePoints h Y) : (cylinderFlip p q).Invertible := by
  refine ⟨reverseFlip (cylinderFlip q p), UnaryEmbedding.ext ?_, UnaryEmbedding.ext ?_⟩ <;>
    exact funext (fun x => Prod.ext rfl (bounce_bounce x.2))

theorem boundaryPieceFlip_twoWay (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) :
    (boundaryPieceFlip P b p).Invertible := by
  cases b
  · exact ⟨reverseFlip (boundaryPieceFlip P true p), UnaryEmbedding.ext rfl, UnaryEmbedding.ext rfl⟩
  · exact ⟨reverseFlip (boundaryPieceFlip P false p), UnaryEmbedding.ext rfl,
        UnaryEmbedding.ext rfl⟩

variable {k : Manifold.Collars.OrientedEmbedding Y Y'} {p q : SurfacePoints h Y}
  {p' q' : SurfacePoints h Y'}
    {P : BoundaryPiece Y} {P' : BoundaryPiece Y'}

theorem cylinderFlip_route (hp : PushesMarking k p p') (hq : PushesMarking k q q') :
    (cylinderFlip q p).seq (cylinderRoute hp hq).minus =
      (cylinderRoute hq hp).seq (cylinderFlip q' p') := UnaryEmbedding.ext rfl

theorem boundaryPieceFlip_route (f : PieceEmbedding k P P') (b : Bool) (hp : PushesMarking k p p') :
    (boundaryPieceFlip P b p).seq (f.route (!b) hp).minus =
      (f.route b hp).seq (boundaryPieceFlip P' b p') := UnaryEmbedding.ext rfl

theorem cylinderFlip_square (hp : PushesMarking k p p') (hq : PushesMarking k q q') :
    (cylinderFlip q p).classArrow.singletonMap ≫ (minus h).functor.map
      (cylinderRoute hp hq).classArrow.singletonMap =
      (cylinderRoute hq hp).classArrow.singletonMap ≫
        (cylinderFlip q' p').classArrow.singletonMap := by
  rw [UnaryEmbedding.minus_line]
  exact UnaryEmbedding.line_square _ _ _ _ (cylinderFlip_route hp hq)

theorem boundaryPieceFlip_square (f : PieceEmbedding k P P') (b : Bool)
    (hp : PushesMarking k p p') :
    (boundaryPieceFlip P b p).classArrow.singletonMap ≫ (minus h).functor.map
      (f.route (!b) hp).classArrow.singletonMap =
      (f.route b hp).classArrow.singletonMap ≫
        (boundaryPieceFlip P' b p').classArrow.singletonMap := by
  rw [UnaryEmbedding.minus_line]
  exact UnaryEmbedding.line_square _ _ _ _ (boundaryPieceFlip_route f b hp)

end Geometry.Skein.SeamAction

end

end OAI
