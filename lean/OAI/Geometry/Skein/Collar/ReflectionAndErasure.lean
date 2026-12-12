import OAI.CategoryTheory.DG.DiagramTransport
import OAI.Geometry.Skein.Collar.EndpointTransport
import OAI.Geometry.Skein.Collar.ReflectedEmbeddings
import OAI.Geometry.Skein.Collar.SmallColors

/-!
Reflection and phase forgetting transport closed expressions, their boundary labels and the
comparison span at a single color.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SpatialAlgebra

namespace CategoryTheory.DG.SplitDiagram

lemma nullaryObject_intro {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DG.DGCat) {x y z : J}
    (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y))
    (f : x ⟶ y) (g : y ⟶ z) :
    P.nullaryObject hx (f ≫ g) = P.nullaryObject hy g := by
  rw [nullaryObject_comp _ _ _ (Active.of_isEmpty hy)]
  let := (HasObjectLabels.unique_obj P hy).some
  exact congrArg _ (Subsingleton.elim ..)

end CategoryTheory.DG.SplitDiagram

namespace Geometry.Skein.Collar
open ComparisonSpan

variable {h k : PhaseMode}

namespace PhaseChange
variable (s : PhaseChange h k)

def mapSingleton (a : BoundaryColor h) :
    s.geometricColor.raw.obj (geometricContext ctx⟦a⟧) ⟶ geometricContext ctx⟦s.color a⟧ :=
  TermContext.select _ _ id Function.injective_id (fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl)

lemma pinch_projects (a) : Projects (s.mapSingleton a) :=
  TermContext.projects_select (x := s.geometricColor.raw.obj (geometricContext ctx⟦a⟧))
    (y := geometricContext ctx⟦s.color a⟧)
    id strictMono_id _

lemma pinch_active (a) : Active (s.mapSingleton a) :=
  ComparisonSpan.lit_active ((TermContext.select_live ..).trans Set.range_id)

def mapEmpty :
    geometricContext ctx⟦⟧ ⟶ s.geometricColor.raw.obj (geometricContext ctx⟦⟧) :=
  TermContext.select _ _ id Function.injective_id (fun i => Fin.elim0 i)

end PhaseChange

def ClosedExpression.switched {a : BoundaryColor h} (x : ClosedExpression a) (s : PhaseChange h k) :
    ClosedExpression (s.color a) :=
  (s.mapEmpty ≫ s.geometricColor.raw.map (geometricArrow x) ≫ s.mapSingleton a).term (0 : Fin 1)

lemma ClosedExpression.geometricArrow_switched {a : BoundaryColor h} (x : ClosedExpression a)
    (s : PhaseChange h k) :
    geometricArrow (x.switched s) =
      s.mapEmpty ≫ s.geometricColor.raw.map (geometricArrow x) ≫ s.mapSingleton a :=
  (geometricArrow_eq ..).mpr rfl

namespace PhaseChange
variable (s : PhaseChange h k)

lemma square_stop {x y} (f : x ⟶ y) :
    s.familyColor.totalMap.map ((atUnit h).map f) = (atUnit k).map
      (s.geometricColor.raw.map f) := by

  refine Grothendieck.ext rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine TermContext.hom_ext fun i => ?_
  exact ExpressionFamily.ext (fun _ => rfl)

lemma imprint_switched {F : GlobalDiagram k} {E : SplitDiagram (TermContext (BoundaryColor k))
      DGCat}
    (Q : ComparisonSpan F E) {a : BoundaryColor h} (x : ClosedExpression a) :
    Q.closedLabel (x.switched s) =
      (Q.pointDiagram.map (s.pinch_active a)).obj
        (Q.familyDiagram.nullaryObject
          ((constantFamily_unit_preservesCuts k).blank _ (s.geometricColor.preservesSlots_raw.blank _
                (isEmpty_vacuum h)))
          (s.familyColor.totalMap.map ((atUnit h).map (geometricArrow x)))) := by
  rw [closedLabel, ClosedExpression.geometricArrow_switched,
      SplitDiagram.nullaryObject_intro Q.pointDiagram _
      (s.geometricColor.preservesSlots_raw.blank _ (isEmpty_vacuum h)), SplitDiagram.nullaryObject_comp _ _ _ (s.pinch_active a),
      square_stop]
  rfl

end PhaseChange

lemma emitProjects {C : Type*} [SubstitutionSystem C] (x : TermContext C) :
    Projects x.toNormalized :=
  TermContext.projects_select (x := x) (y := x.normalize) id strictMono_id _

lemma emitActive {C : Type*} [SubstitutionSystem C] (x : TermContext C) :
    Active x.toNormalized :=
  ComparisonSpan.lit_active ((TermContext.select_live ..).trans Set.range_id)

namespace PhaseChange
variable (s : PhaseChange h k)

lemma pinch_emits (E : SplitDiagram (TermContext (BoundaryColor k)) DGCat) (a : BoundaryColor h) :
    E.map ((erase k).preservesSlots_raw.active (s.pinch_active a)) =
      E.map (emitActive (s.erased.raw.obj ctx⟦a⟧)) :=
  E.mark_projects _ _ ((erase k).preservesSlots_raw.projects (s.pinch_projects a)) (emitProjects _)

lemma pinch_representative (T : SplitDiagram (Index (allSignatures k)) DGCat) (a : BoundaryColor h)
    {f : (ComparisonSpan.projectAtUnit k).obj (s.geometricColor.raw.obj (geometricContext ctx⟦a⟧)) ⟶
          singleton (vertex (s.color a).background)}
    (hf : Active f) (pf : Projects f) :
    T.map ((project_constantFamily_unit_preservesCuts k).active (s.pinch_active a)) ≫
      T.map (representative_active (s.color a)) = T.map hf :=
  (T.map_comp ..).symm.trans (T.mark_projects _ _
    (Projects.comp_mem _ _
      ((project_constantFamily_unit_preservesCuts k).projects (s.pinch_projects a)) (representative_projects _)) pf)

end PhaseChange
end Geometry.Skein.Collar

end

end OAI

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily
open OAI.Geometry.Skein.Collar OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem
  OAI.Geometry.Skein.SeamGrammar.Inset

namespace CategoryTheory.DG

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]

omit [SubstitutionSystem C] in
private theorem nil_of {x : TermContext C} (e : x.len = 0) : x = TermContext.nil := by
  rcases x with ⟨n, c⟩
  change n = 0 at e
  subst n
  exact congrArg (TermContext.mk 0) (funext fun i => i.elim0)

private theorem substitute_nil {c : C} {x y : TermContext C} (t : Term y c)
    (f : x ⟶ y) (e : x.len = 0) (d : y.len = 0) :
    HEq (substitute t f) t := by
  cases nil_of e
  cases nil_of d
  refine heq_of_eq ?_
  rw [show f = 𝟙 _ from TermContext.hom_ext (fun i => Fin.elim0 i), substitute_id]

private theorem substitute_constant {c : C} {x y : TermContext C}
    (t : Term x c) (f : y ⟶ x) (u : Term TermContext.nil c) (e : x.len = 0) (h : HEq t u) :
    substitute t f = weakenClosed y u := by
  cases nil_of e
  cases h
  exact congrArg _ (TermContext.hom_ext (fun i => Fin.elim0 i))

theorem SubstitutionMap.constantTerm_image {p : C → D} (r : SubstitutionMap p) {c : C}
    {t : Term TermContext.nil c} {u : Term TermContext.nil (p c)} (h : HEq (r.term t) u) (x) :
    r.term (weakenClosed x t) = weakenClosed (x.post p) u := by
  rw [weakenClosed, UnaryTerm.map_substitute]
  exact substitute_constant _ _ u rfl h

private theorem UnaryTerm.apply_nil {c d : C} (p : UnaryTerm c d)
    {x y : TermContext C} {t : Term x c} {u : Term y c}
    (e : x.len = 0) (d : y.len = 0) (h : HEq t u) :
    HEq (p.apply t) (p.apply u) := by
  cases nil_of e; cases nil_of d
  cases h; rfl

private theorem term_comp_of_empty {x y z w : TermContext C}
    (f : x ⟶ y) (g : y ⟶ z) (p : z ⟶ w) (i : w.Pos) (j : z.Pos)
    (e : x.len = 0) (d : y.len = 0)
    (h : w.color i = z.color j) (hp : HEq (p.term i) (var z j)) :
    HEq ((f ≫ g ≫ p).term i) (g.term j) := by
  refine HEq.trans (substitute_nil ((g ≫ p).term i) f e d) ?_
  suffices H : ∀ {c} (v : Term z c), c = z.color j → HEq v (var z j) →
      HEq (substitute v g) (g.term j) from H _ h hp
  rintro c v rfl hv
  rw [eq_of_heq hv, substitute_var]

end CategoryTheory.DG

namespace Geometry.Skein.Collar

variable {h k : PhaseMode} {a b : BoundaryColor h}

theorem ClosedExpression.heq_switched (x : ClosedExpression a) (s : PhaseChange h k) :
    HEq (x.switched s) (s.expression x) :=
  term_comp_of_empty s.mapEmpty (s.geometricColor.raw.map (geometricArrow x)) (s.mapSingleton a)
    (0 : Fin 1) (0 : Fin 1) rfl rfl rfl HEq.rfl

theorem ClosedExpression.heq_erase_switched (x : ClosedExpression a) (s : PhaseChange h k) :
    HEq (x.switched s).erase (s.placementClass x.erase) := by
  rw [s.placementClass_erase]
  exact PhaseChange.erase_heq (funext fun i => Fin.elim0 i) rfl (x.heq_switched s)

private theorem PhaseChange.expressionCongr {ι : Type} (s : PhaseChange h k)
    {c d : ι → BoundaryColor h} (e : c = d)
    {x : Expression c a} {y : Expression d a} (hx : HEq x y) :
    HEq (s.expression x) (s.expression y) := by
  cases e; cases hx; rfl

theorem ClosedExpression.switched_square (x : ClosedExpression a) :
    HEq ((x.switched .minus).switched .minus) x :=
  ((x.switched .minus).heq_switched .minus).trans <|
    (PhaseChange.minus.expressionCongr (funext (fun i => Fin.elim0 i))
        (x.heq_switched .minus)).trans
      (PhaseChange.expression_sq x)

theorem ClosedExpression.switched_minus_bijective (a : BoundaryColor h) :
    Function.Bijective (fun x : ClosedExpression a => x.switched .minus) := by
  constructor
  · intro x y e
    apply eq_of_heq
    exact x.switched_square.symm.trans (by rw [show x.switched .minus = _ from e]; exact y.switched_square)
  intro y
  have h :
      ∀ (b : BoundaryColor h), b = a.minus.minus → ∃ x : ClosedExpression b,
        HEq (x.switched .minus) y := by
    rintro _ rfl
    exact ⟨_, y.switched_square⟩
  obtain ⟨x, e⟩ := h a a.minus_minus.symm
  exact ⟨x, eq_of_heq e⟩

namespace UnaryEmbedding

theorem switched_sendClosedExpression (s : PhaseChange h k) (p : UnaryEmbedding a b)
    (x : ClosedExpression a) :
    (p.sendClosedExpression x).switched s = (s.unaryEmbedding p).sendClosedExpression
      (x.switched s) := by
  apply eq_of_heq
  refine ((p.sendClosedExpression x).heq_switched s).trans ?_
  change HEq (s.geometricColor.term (p.geometricArrow.apply (x := geometricContext ctx⟦⟧) x))
    ((s.unaryEmbedding p).geometricArrow.apply (x := geometricContext ctx⟦⟧) (x.switched s))
  rw [UnaryTerm.map_apply, s.map_tooth]
  exact UnaryTerm.apply_nil _ rfl rfl (x.heq_switched s).symm

theorem Invertible.send_bijective {p : UnaryEmbedding a b} (h : p.Invertible) :
    Function.Bijective p.sendClosedExpression := by
  obtain ⟨q, l, r⟩ := h
  exact Function.bijective_iff_has_inverse.mpr
    ⟨q.sendClosedExpression,fun _ => by rw [← sendClosedExpression_seq,l,sendClosedExpression_refl],
      fun _ => by rw [← sendClosedExpression_seq,r,sendClosedExpression_refl]⟩

def Invertible.inverseReflectionEquiv {p : UnaryEmbedding a b.minus} (h : p.Invertible) :
    ClosedExpression a ≃ ClosedExpression b :=
  (Equiv.ofBijective p.sendClosedExpression h.send_bijective).trans
    (Equiv.ofBijective _ (ClosedExpression.switched_minus_bijective b)).symm

theorem Invertible.reflectionEquiv_switched {p : UnaryEmbedding a b.minus} (h : p.Invertible) (x) :
    (h.inverseReflectionEquiv x).switched .minus = p.sendClosedExpression x :=
  (Equiv.ofBijective _ (ClosedExpression.switched_minus_bijective b)).apply_symm_apply _

private theorem sendClosedExpression_heq_of_id {b : BoundaryColor h} (p : UnaryEmbedding a b) (e : b = a)
    (j : HEq p.ambient.f (@id a.region.chamber.inside.X)) (x : ClosedExpression a) :
    HEq (p.sendClosedExpression x) x := by
  cases e
  rw [show p = refl _ from UnaryEmbedding.ext (eq_of_heq j), sendClosedExpression_refl]

theorem Invertible.reflectionEquiv_sq
    {p : UnaryEmbedding a b.minus} {q : UnaryEmbedding b a.minus}
    (h : p.Invertible) (h' : q.Invertible)
    (inv : ∀ x, q.ambient.f (p.ambient.f x) = x) (x) :
    h'.inverseReflectionEquiv (h.inverseReflectionEquiv x) = x := by
  refine eq_of_heq ((ClosedExpression.switched_square _).symm.trans ?_)
  rw [reflectionEquiv_switched, switched_sendClosedExpression, reflectionEquiv_switched,
      ← sendClosedExpression_seq]
  exact sendClosedExpression_heq_of_id _ a.minus_minus (heq_of_eq (funext inv)) _

theorem Invertible.reflectionEquiv_square
    {a' b' : BoundaryColor h} {p : UnaryEmbedding a b.minus} {p' : UnaryEmbedding a' b'.minus}
    (h : p.Invertible) (h' : p'.Invertible)
    (f : UnaryEmbedding a a') (g : UnaryEmbedding b b')
    (e : p.seq g.minus = f.seq p') (x) :
    g.sendClosedExpression (h.inverseReflectionEquiv x) = h'.inverseReflectionEquiv
      (f.sendClosedExpression x) := by
  apply (ClosedExpression.switched_minus_bijective _).injective
  change ClosedExpression.switched _ .minus = ClosedExpression.switched _ .minus
  rw [switched_sendClosedExpression, reflectionEquiv_switched, reflectionEquiv_switched,
      ← sendClosedExpression_seq, ← sendClosedExpression_seq]
  exact congrArg (fun k => k.sendClosedExpression x) e

end UnaryEmbedding
end Geometry.Skein.Collar

namespace Geometry.Skein.SeamAction

open Manifold.Gluing Manifold.Cutting

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}

def cylinderReverse (p q : SurfacePoints h Y) :
    ClosedExpression (intervalColor p q) ≃ ClosedExpression (intervalColor q p) :=
  (cylinderFlip_twoWay p q).inverseReflectionEquiv

def boundaryPieceReverse (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) :
    ClosedExpression (P.markedBoundary b p) ≃ ClosedExpression (P.markedBoundary (!b) p) :=
  (boundaryPieceFlip_twoWay P b p).inverseReflectionEquiv

theorem cylinderReverse_switched (p q : SurfacePoints h Y) (x) :
    (cylinderReverse p q x).switched .minus = (cylinderFlip p q).sendClosedExpression x :=
  UnaryEmbedding.Invertible.reflectionEquiv_switched ..

theorem boundaryPieceReverse_switched (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) (x) :
    (boundaryPieceReverse P b p x).switched .minus = (boundaryPieceFlip P b p).sendClosedExpression
      x :=
  UnaryEmbedding.Invertible.reflectionEquiv_switched ..

theorem cylinderReverse_sq (p q : SurfacePoints h Y) (x) :
    cylinderReverse q p (cylinderReverse p q x) = x :=
  UnaryEmbedding.Invertible.reflectionEquiv_sq (cylinderFlip_twoWay p q) (cylinderFlip_twoWay q p)
    (fun y => Prod.ext rfl (bounce_bounce y.2)) _

theorem boundaryPieceReverse_sq (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) (x) :
    HEq (boundaryPieceReverse P (!b) p (boundaryPieceReverse P b p x)) x := by
  cases b <;> exact heq_of_eq (UnaryEmbedding.Invertible.reflectionEquiv_sq _ _ (fun _ => rfl) _)

variable {p q : SurfacePoints h Y} {p' q' : SurfacePoints h Y'}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {P : BoundaryPiece Y} {P' : BoundaryPiece Y'}

theorem cylinderReverse_route (hp : PushesMarking k p p') (hq : PushesMarking k q q') (x) :
    (cylinderRoute hq hp).sendClosedExpression (cylinderReverse p q x) =
      cylinderReverse p' q' ((cylinderRoute hp hq).sendClosedExpression x) :=
  UnaryEmbedding.Invertible.reflectionEquiv_square _ _ _ _ (cylinderFlip_route hq hp) _

theorem boundaryPieceReverse_route (f : PieceEmbedding k P P') (b : Bool)
    (hp : PushesMarking k p p') (x) :
    (f.route (!b) hp).sendClosedExpression (boundaryPieceReverse P b p x) =
      boundaryPieceReverse P' b p' ((f.route b hp).sendClosedExpression x) :=
  UnaryEmbedding.Invertible.reflectionEquiv_square _ _ _ _ (boundaryPieceFlip_route f b hp) _

end Geometry.Skein.SeamAction

end

end OAI
