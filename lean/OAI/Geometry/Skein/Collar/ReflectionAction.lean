import OAI.CategoryTheory.DG.NormalizedSubstitution
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.Collar.NormalizedReflection

/-!
Normalizing reflection on the equivariant model recovers its action on closed geometric expressions.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing
open OAI.CategoryTheory.DG.DGCat ComparisonSpan

variable {S : PhasePair} {R : S.Reflection} {h : PhaseMode}
variable {X Y : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {a b : BoundaryColor h}

namespace Reflection

private theorem equal (X : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    (reflection h).preservesCuts.oppositePull.obj X = (minus_preservesCuts h).oppositePull.obj X :=
  PreservesCuts.pullObj_eq_of (reflection h).preservesCuts (minus_preservesCuts h)
    (Collar.minus h).functor_eq_raw.symm ((SplitDiagram.post _ opp).obj X)

private theorem eqToHom_map {x y : TermContext (BoundaryColor h)} (e : x = y)
    {f : x ⟶ y} (u : f = eqToHom e) (w : Active f) :
    opp.map (X.map w) =
      eqToHom (congrArg (fun z => opp.obj (X.obj z)) e) := by
  cases e; cases u.symm
  erw [X.map_id, opp.map_id]
  rfl

variable (m : (opInvolution.diagramInvolution (reflection h)).Equivariant X)

def normalize : Reflection X :=
  ((asIso m.hom) ≪≫ asIso (SplitDiagram.castHom (equal X))).symm

theorem normalize_inv (c) :
    (normalize m).inv.app c =
      m.component c ≫ opp.map (X.map (emitActive ((Collar.minus h).raw.obj c))) := by
  rw [eqToHom_map _ ((Collar.minus h).raw.obj c).toNormalized_eq]; rfl

end Reflection

open SeamGrammar.Inset

theorem PhaseChange.map_lyric {k : PhaseMode} (s : PhaseChange h k) (u : ClosedExpression a) :
    s.erased.functor.map (termArrow (x := ctx⟦⟧) (c := a) u.erase) =
      termArrow (x := ctx⟦⟧) (c := s.color a) (u.switched s).erase := by
  rw [SubstitutionMap.map_termArrow]
  refine congrArg _ (Eq.trans (s.erased.normalizedTerm_if_constantTerm ?_) (weakenClosed_nil _))
  exact (congrArg _ (weakenClosed_nil _)).symm.trans
    (s.erased.constantTerm_image (u.heq_erase_switched s).symm _)

private theorem vignette_op {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DGCat) {x y : J} (w : IsEmpty (Slot x)) (t : x ⟶ y) :
    ((SplitDiagram.post _ opp).obj P).nullaryObject w t = P.nullaryObject w t := by
  let := (HasObjectLabels.unique_obj P w).some
  exact congrArg
    (P.map (Active.of_isEmpty w (f := t))).obj (Subsingleton.elim ..)

private theorem reflect_closedExpression (X : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (u : ClosedExpression a) :
    ((minus_preservesCuts h).oppositePull.obj X).closedTermValue (c := a) u.erase =
      X.closedTermValue (c := a.minus) (u.switched .minus).erase := by
  refine Eq.trans (vignette_op ((minus_preservesCuts h).pullObj X)
    (inferInstanceAs (IsEmpty (Fin 0))) (termArrow (x := ctx⟦⟧) (c := a) u.erase)) ?_
  rw [SplitDiagram.nullaryObject_pull]
  erw [PhaseChange.minus.map_lyric]
  rfl

theorem Reflection.hom_closedExpression (x : Reflection X) (u : ClosedExpression a) :
    (x.hom.app ctx⟦a⟧).obj
      (X.closedTermValue (c := a.minus) (u.switched .minus).erase) =
      X.closedTermValue (c := a) u.erase := by
  rw [← reflect_closedExpression]
  exact SplitDiagram.nullaryObject_natural ..

theorem Reflection.reflectionEquiv_closedExpression (x : Reflection X)
    (p : UnaryEmbedding a b.minus) (u : ClosedExpression a) (v : ClosedExpression b)
    (e : v.switched .minus = p.sendClosedExpression u) :
    (x.reflectionEquiv p).obj (X.closedTermValue (c := a) u.erase) =
      X.closedTermValue (c := b) v.erase := by
  change (x.hom.app ctx⟦b⟧).obj ((p.liftToClasses X).obj
    (X.closedTermValue (c := a) u.erase)) = _
  rw [← p.nullaryValue_sendClosedExpression, ← e]
  exact x.hom_closedExpression v

namespace EquivariantModel
variable (M : EquivariantModel R)

def reflectionE (h : PhaseMode) : Reflection (M.classDiagram h) :=
  Reflection.normalize (M.reflectClasses h)

theorem reflectClosed_reflection (a : BoundaryColor h) :
    M.reflectClosed a ≫ opp.map ((M.comparisonSpan h).toClasses a.minus) =
      (M.comparisonSpan h).toClasses a ≫ (M.reflectionE h).inv.app ctx⟦a⟧ := by
  rw [M.reflectClosed_toClasses, reflectionE, Reflection.normalize_inv]

end EquivariantModel

end

end OAI.Geometry.Skein.Collar
