import OAI.Geometry.Skein.Collar.EndpointTransport
import OAI.Geometry.Skein.Collar.UnitAndStack
import OAI.Geometry.Skein.CupDescent.PointedCospans
import OAI.Geometry.Skein.NormalizedRealization

/-!
The two legs of the pointed cospan act on identity, concatenation and reflection of labeled
operations.
-/

namespace OAI.Geometry.Skein.CupDescent.PointedCospan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

open Opposite Collar.ComparisonSpan RealizationFunctors CylinderReparam

variable {h : PhaseMode} {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2)
  (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

abbrev left := intervalColor s.tgt s.src

abbrev right := intervalColor s.src s.tgt

abbrev middle := intervalColor s.tgt s.tgt

abbrev pairObject := geometricContext ctx⟦left Y i s, right Y i s⟧

abbrev singletonContext (a : BoundaryColor h) := geometricContext ctx⟦a⟧

abbrev unitMapStub := unitClosedExpression s.tgt

abbrev stackCylinders := stackUnaryExpression s.tgt s.src s.tgt (forkStrips .half)

abbrev reverseCylinder := cylinderFlip s.tgt s.src

private abbrev fiberIncl :=
  Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (FamilyColor h))
    (op Topology.Prism.unit)

private abbrev UnitFiber (h : PhaseMode) := FamilyColor h (op Topology.Prism.unit)

private theorem obj_congr {n} {c d : Fin n → UnitFiber h} (f : ∀ j, c j = d j) :
    fiberIncl.obj (TermContext.mk n c) = fiberIncl.obj (TermContext.mk n d) := by cases funext f; rfl

lemma up_source :
    (atUnit h).obj (pairObject Y i s) = (spacedFunctor h Y).obj (cospan Y i s).src := by
  apply obj_congr (n := 2)
  intro j; fin_cases j <;> rfl

lemma up_target :
    (atUnit h).obj (singletonContext (middle Y i s)) = (spacedFunctor h Y).obj (cospan Y i s).tgt :=
  obj_congr (n := 1) (fun j => by fin_cases j; rfl)

lemma up_base :
    (atUnit h).obj (geometricContext ctx⟦⟧) = (spacedFunctor h Y).obj (cospan Y i s).base :=
  obj_congr (n := 0) (fun j => j.elim0)

lemma up_right :
    (atUnit h).obj (singletonContext (right Y i s)) = (spacedFunctor h Y).obj (positiveObj Y i s) :=
  obj_congr (n := 1) (fun j => by fin_cases j; rfl)

lemma up_left :
    (atUnit h).obj (singletonContext (left Y i s)) =
      (spacedFunctor h Y).obj ((reflectSpaced h Y).obj (positiveObj Y i s)) :=
  obj_congr (n := 1) (fun j => by fin_cases j; rfl)

private lemma across {n} {x x' : Fin n → UnitFiber h} {y y' : Fin 1 → UnitFiber h}
    {f : TermContext.mk n x ⟶ TermContext.mk 1 y} {g : TermContext.mk n x' ⟶ TermContext.mk 1 y'}
    (hx : ∀ j, x j = x' j) (hy : ∀ j, y j = y' j)
    (p : ∀ t, HEq ((f.term (0 : Fin 1)).expressionAt t) ((g.term (0 : Fin 1)).expressionAt t)) :
    HEq (fiberIncl.map f) (fiberIncl.map g) := by
  cases funext hx; cases funext hy
  cases TermContext.hom_ext (f := f) (g := g) fun i => by
    change Fin 1 at i
    fin_cases i
    exact ExpressionFamily.ext (fun t => eq_of_heq (p t))
  rfl

private lemma format_preserves_operation {n} {c : Fin n → BoundaryColor h} {b : BoundaryColor h}
    (t : Placement c b) : HEq t.expression t.format.expression := by
  have z {d : Fin n → BoundaryColor h} (e : ∀ i, c i = d i) :
      HEq t.expression (t.retag e).expression := by cases funext e; rfl
  exact z _

lemma up_unitMap :
    HEq ((atUnit h).map (geometricArrow (unitMapStub Y i s))) ((spacedFunctor h Y).map
        (cospan Y i s).pointMap) := by
  refine across (n := 0) (fun j => j.elim0) (fun j => by fin_cases j; rfl) fun t => ?_
  let tap := ((LabeledBoundary.read (unitMapTerm Y i s)).sample t).operationAt
  have h : unitPlacement s.tgt = tap.format :=
    Placement.vac_eq _ _ (Set.ext fun j => Fin.elim0 j)
  exact (heq_of_eq (congrArg Placement.expression h)).trans (format_preserves_operation tap).symm

lemma up_concatMap :
    HEq ((atUnit h).map (geometricArrow (stackCylinders Y i s).expression))
      ((spacedFunctor h Y).map (cospan Y i s).arrow) := by
  refine across (n := 2) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j; rfl) fun t => ?_
  let z := (LabeledBoundary.read (concatMapTerm Y i s)).sample t
  have l : ⟨(0 : Fin 2), .refl _, OrderedPair.half.l⟩ ∈ z.tiles := List.mem_cons_self
  have r : ⟨(1 : Fin 2), .refl _, OrderedPair.half.r⟩ ∈ z.tiles :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have h : z.operationAt.format = stackPlacement s.tgt s.src s.tgt (forkStrips .half) :=
    eq_stackPlacement _ (hl := z.in_used l) (hr := z.in_used r)
      (congrArg (fun w => w.ambient.f) (z.operationAt_band l)) (congrArg (fun w => w.ambient.f) (z.operationAt_band r))
  exact (heq_of_eq (congrArg Placement.expression h.symm)).trans
    (format_preserves_operation z.operationAt).symm

private theorem via_var
    (x : Fin 2 → LabeledBoundary.SpacedBoundary h Y (op Topology.Prism.unit))
    (a : Fin 2 → BoundaryColor h) (e : ∀ j, a j = (x j).operationMap)
    (j : Fin 2) (t : Topology.Prism.unit) :
    HEq (Expression.var a j)
      ((((LabeledBoundary.raiseParameterHeight h Y).map _).term (SubstitutionSystem.var
              (TermContext.mk _ x) j)).expressionAt t) := by
  cases funext e
  rw [SubstitutionMap.variable_eq]
  rfl

lemma up_toLeft :
    HEq ((atUnit h).map (splitPair (left Y i s) (right Y i s)).fst)
      ((spacedFunctor h Y).map (forkR Y i s)) := by
  refine across (n := 2) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j; rfl) fun t => ?_
  exact via_var Y (source Y i s).obj.color ctx⟦left Y i s, right Y i s⟧.color
    (fun j => by fin_cases j <;> rfl) 0 t

lemma up_toRight :
    HEq ((atUnit h).map (splitPair (left Y i s) (right Y i s)).snd)
      ((spacedFunctor h Y).map (forkL Y i s)) := by
  refine across (n := 2) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j; rfl) fun t => ?_
  exact via_var Y (source Y i s).obj.color ctx⟦left Y i s, right Y i s⟧.color
    (fun j => by fin_cases j <;> rfl) 1 t

open OAI.CategoryTheory.DG.UnaryTerm SeamGrammar.Inset

private lemma reindex_pointwise {a b : Fin 1 → UnitFiber h} (p : ∀ j, UnaryTerm (a j) (b j))
    (t : Topology.Prism.unit) :
    HEq (((reverseMap p).term (0 : Fin 1)).expressionAt t) ((p 0).term.expressionAt t) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = (fun _ => c) := ⟨a 0, funext fun j => by fin_cases j; rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = (fun _ => d) := ⟨b 0, funext fun j => by fin_cases j; rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = (fun _ => q) := ⟨p 0, funext fun j => by fin_cases j; rfl⟩
  rw [UnaryTerm.reverseMap_one]
  have e : q.apply (SubstitutionSystem.var (TermContext.only c) (0 : Fin 1)) = q.term := by
    have k :
        single (SubstitutionSystem.var (TermContext.only c) (0 : Fin 1)) = 𝟙 (TermContext.only c) :=
      TermContext.hom_ext fun i => by change Fin 1 at i; fin_cases i; rfl
    rw [apply, k, substitute_id]
  exact heq_of_eq (congrArg (fun m => m.expressionAt t) e)

lemma map_reverseCylinder :
    HEq ((atUnit h).map (geometricArrow (reverseCylinder Y i s).unaryExpression.expression))
      ((spacedFunctorR h Y).hom.app (positiveObj Y i s)) := by
  refine across (n := 1) (fun j => by fin_cases j; rfl) (fun j => by fin_cases j; rfl) fun t => ?_
  exact (format_preserves_operation (reverseCylinder Y i s).placement).symm.trans (reindex_pointwise
    (fun j => realizeLabel h Y _ ((positivePath Y i s).obj.color j)) t).symm

end

end OAI.Geometry.Skein.CupDescent.PointedCospan
