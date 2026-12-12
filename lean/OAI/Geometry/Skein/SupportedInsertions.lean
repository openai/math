import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
Specialize disjoint insertion to one and two inputs. Supported unary and binary operations
preserve the interpretation of the inserted tangles.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing Skein.FramedCurve Set Function
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {F : Skein.TangleOperad} {h : PhaseMode} {L M N : Manifold.Collars.CollaredPiece 2}

namespace Skein.FramedCurve
open Manifold.Gluing
variable {X : OpenManifold 3} [T2Space X.X]

namespace Ribbon

lemma many_unit {a : Unit → Ribbon X} (d : PairwiseDisjoint a) :
    many a d = a () := by
  have e : (many a d).s = (a ()).s := by
    rw [many_s]
    exact Subset.antisymm (iUnion_subset (fun | () => Subset.rfl)) (subset_iUnion (fun i => (a i).s) ())
  exact Ribbon.ext e (fun _ hx => many_v d (i := ()) (e ▸ hx))

lemma many_bool {a : Bool → Ribbon X} (d : PairwiseDisjoint a) :
    many a d = (a false).union (a true) (d (by decide)) := by
  rw [union_eq]
  congr 1
  funext b; cases b <;> rfl

end Ribbon

namespace ColoredLink

lemma many_bool {a : Bool → ColoredLink X} (d : Sep a) :
    many a d = (a false).union (a true) (d (by decide)) := by
  apply ext
  · rw [many_blue, Fintype.sum_bool, add_comm]
    rfl
  · rw [many_red, Fintype.sum_bool, add_comm]
    rfl

end ColoredLink
end Skein.FramedCurve

section Binary
variable {B : Bool → Manifold.Collars.CollaredPiece 2}

abbrev Skein.TangleOperad.twoOp (F : Skein.TangleOperad) (i : ∀ j, Skein.TangleOperad.Color h (B j))
    (k : Skein.TangleOperad.Color h N)
    (p : Insertion (fun j => (i j).background) k.background)
    (x : F.category (i false)) (y : F.category (i true)) : F.category k :=
  F.insertion i k p (both x y)

end Binary

section Supported
variable {s t u : PhasedSite h}

namespace Skein.EnhancedSewing

lemma UnaryOp.Supported.supportedOnImages {p : UnaryOp s t} (d : p.Supported) :
    (phasedUnary p).SupportedOnImages := by
  intro a x hx
  by_contra ne
  exact hx (mem_iUnion_of_mem () (d.1 (a ()) ne))

lemma BinaryOp.Supported.supportedOnImages {p : BinaryOp s t u} (d : p.Supported) :
    (phasedBinary p).SupportedOnImages := by
  intro a x hx
  by_contra ne
  rcases d.1 (a false) (a true) ne with m|m
  · exact hx (mem_iUnion_of_mem false m)
  · exact hx (mem_iUnion_of_mem true m)

lemma BinaryOp.disjoint_placedLinks (p : BinaryOp s t u) (a b) :
    Disjoint (Ribbon.place a p.leftEmbedding).s (Ribbon.place b p.rightEmbedding).s :=
  p.underlying.disjointRanges.mono (image_subset_range ..) (image_subset_range ..)

end Skein.EnhancedSewing

namespace Skein.TangleOperad

abbrev insertOne (F : TangleOperad) (p : UnaryOp s t) :=
  F.one (Color.ofBoundary s) (Color.ofBoundary t) (phasedUnary p)

abbrev insertTwo (F : TangleOperad) (p : BinaryOp s t u) :=
  F.twoOp (fun j => Color.ofBoundary (pairAt s t j)) (Color.ofBoundary u) (phasedBinary p)

lemma OperadLaws.insertOne_objectOfBasedTangle (P : F.OperadLaws) (p : UnaryOp s t)
    (a : EnhancedSewing.PhasedTangle s) :
    (F.category (Color.ofBoundary t)).Isomorphic (F.insertOne p (F.objectOfBasedTangle a))
      (F.objectOfBasedTangle (p.obj a)) :=
  P.compatible_objects (fun _ => Color.ofBoundary s) (Color.ofBoundary t) (phasedUnary p)
    (fun _ => decoratedTangle a)

lemma OperadLaws.insertTwo_objectOfBasedTangle (P : F.OperadLaws) (p : BinaryOp s t u)
    (a : EnhancedSewing.PhasedTangle s) (b : EnhancedSewing.PhasedTangle t) :
    (F.category (Color.ofBoundary u)).Isomorphic (F.insertTwo p (F.objectOfBasedTangle a)
        (F.objectOfBasedTangle b)) (F.objectOfBasedTangle (p.obj a b)) := by
  have t :=
    P.compatible_objects (fun j => Color.ofBoundary (pairAt s t j)) (Color.ofBoundary u)
      (phasedBinary p)
    (both (decoratedTangle a) (decoratedTangle b))
  rw [← both_eta (fun _ => F.objectOfTangle _ _)] at t
  exact t

end Skein.TangleOperad
end Supported

lemma Skein.PhasedTangle.Insertion.supportedOnImages_of_gauge {s t : Background h M}
    (p : Unary s t) (hp : (p.placements ()).f = id) : p.SupportedOnImages := by
  intro _ x hx
  exact (hx (mem_iUnion_of_mem () (show x ∈ range (p.placements ()).f from
    ⟨x, congrFun hp _⟩))).elim

end

end OAI.Geometry
