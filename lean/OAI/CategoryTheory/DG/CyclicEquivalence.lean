import OAI.CategoryTheory.DG.BarColimitCriterion
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.EdgeCocones
import OAI.CategoryTheory.DG.MoritaInvariance

/-!
Base change on a doubled edge identifies free generators and implies that the cyclic module cocone
induces a derived equivalence.
-/

/-! ## Edge Beck–Chevalley -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open VertexString Seam PathColor.SingleEdge

variable {s : Seam.{0}} (a : PathColor.SingleEdge s.Node)

theorem PathColor.SingleEdge.pair_barMap :
    VertexString.barMap a.pair.hom = mergeTwo a.tgt a.src a.tgt a.tgt a.tgt := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i <;> funext e <;> cases e <;> rfl

theorem PathColor.SingleEdge.toInitial_barMap :
    VertexString.barMap (palindromeMap (.toInitial a.vertexString)) =
      RR a.tgt a.src a.tgt a.tgt ≫ left a.src a.tgt a.src := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  change Fin 1 at i
  fin_cases i; funext e; cases e <;> rfl

theorem PathColor.SingleEdge.loop_right (q : s.Node) :
    VertexString.barMap ((loop q).vertex (Fin.last 1)) = right q q q := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  change Fin 1 at i
  fin_cases i; funext e; cases e <;> rfl

namespace SplitDiagram

variable (X : SplitDiagram (TermContext s.Color) DG.DGCat)

theorem mergeAt_eq :
    X.mergeAt a = X.act (mergeTwo a.tgt a.src a.tgt a.tgt a.tgt) :=
  congrArg X.act a.pair_barMap

theorem collapseAt_eq :
    X.collapseAt a = X.act (RR a.tgt a.src a.tgt a.tgt) ≫ X.act (left a.src a.tgt a.src) :=
  (congrArg X.act a.toInitial_barMap).trans (X.act_comp _ _)

variable {X} {z : DG.DGCat} (t : X.barDiagram ⟶ (const _).obj z)

theorem loop_right (q : s.Node) :
    t.app (loop q) = X.act (right q q q) ≫ leg t q := by
  rw [← PathColor.SingleEdge.loop_right q]
  exact ((t.naturality ((loop q).vertex (Fin.last 1))).trans (comp_id _)).symm

open BarGluing

theorem mergeAt_BC [HasBarGluing]
    (seg : X.Segal) (rig : X.Rigid) (col : IsHocolim (ho t)) :
    BeckChevalley (X.mergeAt a) (X.collapseAt a) (t.app (loop a.tgt)) (leg t a.src) := by
  rw [mergeAt_eq, collapseAt_eq, SplitDiagram.loop_right]
  exact (HasBarGluing.right_right seg rig a.tgt a.src a.tgt a.tgt).snd.vert
    (HasBarGluing.span seg rig col a.src a.tgt).snd

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.CenteredDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift TotalRepOver
open DGModule hiding assoc

section

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {Y : ModuleDiagram A}
  {Z : DG.DGCat}
  (C : ModuleCocone K Y Z) (v : C.LiftsToSegalRep)

def FreeEdgeCriterion : Prop :=
  ∀ (p : V) (B : DGModule (Y.atVertex p)) (_ : ProjectivelyCofibrant B)
    (E : DGModule Z) (u : B ⟶ (C.raw.obj E).atVertex p),
    UniversalArrow (derivedRestrict (C.leg p)) (ho (u ≫ (C.evalIsoApp p E).hom)) →
    (v.lift.obj (.of E)).FreeAtEdges (ho u)

private theorem universalOver_hp (h : FreeEdgeCriterion C v)
    (p : V) (B : DGModule (Y.atVertex p)) (b : ProjectivelyCofibrant B) :
    ∃ (E : DGModule Z) (u : DerivedHom B (restrict (C.leg p) E)),
    UniversalArrow (derivedRestrict (C.leg p)) u ∧
    (v.lift.obj (.of E)).FreeAtEdges
      (v := p) (u ≫ (v.evalIso p).symm.hom.app (.of E)) := by
  let E := (push (C.leg p)).obj B
  let i := (pushPullAdj (C.leg p)).unit.app B
  refine ⟨E, ho i, b.universalArrow _, ?_⟩
  change SegalRep.FreeAtEdges (v.lift.obj (.of E)) (ho i ≫ ho (C.evalIsoApp p E).inv)
  rw [← ho_comp]
  apply h p B b
  rw [Category.assoc, Iso.inv_hom_id, comp_id]
  exact b.universalArrow _

private theorem universalOver_all (h : FreeEdgeCriterion C v)
    (p : V) (B : DGModule (Y.atVertex p)) :
    ∃ (E : DGModule Z) (u : DerivedHom B (restrict (C.leg p) E)),
    UniversalArrow (derivedRestrict (C.leg p)) u ∧
    (v.lift.obj (.of E)).FreeAtEdges
      (v := p) (u ≫ (v.evalIso p).symm.hom.app (.of E)) := by
  obtain ⟨E, u, e, g⟩ := universalOver_hp C v h p _ (projCof_resolve B)
  refine ⟨E, inv (ho (augment.app B)) ≫ u, e.pre _, ?_⟩
  rw [Category.assoc]
  exact g.pre _

theorem isDerivedEquivalence_of_freeEdgeCriterion (k : K.Segal) (y : Y.Segal)
    (detect : ∀ ⦃M N : DGModule Z⦄ (f : DerivedHom M N),
      (∀ q, IsIso (derivedRestrict (C.leg q) f)) → IsIso f)
    (h : FreeEdgeCriterion C v) :
    C.IsDerivedEquivalence :=
  ⟨v,
    (SegalRep.hasFreeModules k y).isEquivalence_of_generator_test v.exactSums C.leg detect
      (fun q => (v.evalIso q).symm) (fun p _ => universalOver_all C v h p _)⟩

open VertexString

/-- Local condition at the edge, only requiring the three-edge data. -/
def UniversalAtEdge {R P T S D : TotalRep} (peel : R ⟶ P ⊗ T)
    (stride : R ⟶ S) (leg : T ⟶ D) : Prop :=
  ∀ (bright : FiberQuasi peel)
    (B : DGModule T.base) (_ : ProjectivelyCofibrant B) (u : B ⟶ T.rep),
    TotalRep.DerivedCocartesian (EdgeLift.into T u ≫ leg) →
    UniversalArrow (derivedRestrict stride.base)
      (derivedTensorPull peel.base P.rep (ho u) ≫
        (WeakEq.isoHo (show WeakEq peel.hom from bright)).inv ≫ ho stride.hom)

theorem EdgeCocone.universalAtEdge {f : PointedTarget} {P : DGModule f.src} {Q : DGModule f.tgt}
    {s : RepresentableLift f P Q} {R L T S D : TotalRep} {r : EdgeLift s R L T}
    (H : EdgeCocone r S D)
    (bc : BeckChevalley r.contract.base H.action.base H.close.base H.source.base)
    (w : WeakEq r.splitCenter.base) :
    UniversalAtEdge r.split H.action H.target :=
  fun b _ hp u d => H.universalArrow_hp bc hp u d b w

theorem freeEdgeCriterion_universalAtEdge
    (wide : ∀ (p q : V) (E : DGModule Z),
      UniversalAtEdge ((C.raw.obj E).total.split (.finish tune⟦q, p⟧))
        ((C.raw.obj E).total.map (.consume (.one q) p))
        (mkHomOver ((C.raw.obj E).atVertex p) E (C.leg p) (C.evalIsoApp p E).hom)) :
    FreeEdgeCriterion C v := by
  intro p B hp E u d q
  have e := wide p q E (v.segal E (.finish tune⟦q, p⟧)) B hp u d
  exact e

end

namespace CyclicModule

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
  (c : X.barDiagram ⟶ (const _).obj Z)
  (h : X.SegalCof)

include h

theorem liftsToSegalRep : (cocone c).LiftsToSegalRep :=
  (cocone c).liftsToSegalRep fun E =>
    (CyclicModule.lift c E).segal (DoubledAlgebra.segalWithCenterCofibrations
        h.paths).cofibrationOnCenters (segalWithCenterCofibrations c h)

variable (E : DGModule Z) (a : PathColor.SingleEdge s.Node)

lemma splitCenter_weakEq :
    WeakEq (edgeLift c E a).splitCenter.base :=
  show WeakEq (X.loopSplit a.tgt) from h.segal _

abbrev consume (p q : s.Node) :
    Edge.edgeObj true (PathColor.SingleEdge.literal q p) ⟶ Edge.vertexObj true q :=
  CenteredString.Path.plainHom (.consume (.one q) p)

variable [BarGluing.HasBarGluing] (rig : X.Rigid) (col : IsHocolim (ho c))

include rig col

lemma edgeCocone_bc (i : Edge.edgeObj true a ⟶ Edge.vertexObj true a.src) :
    BeckChevalley (edgeLift c E a).contract.base
      (edgeCocone c E a i).action.base
      (edgeCocone c E a i).close.base
      (edgeCocone c E a i).source.base := by
  have e : i = toInitial a := by
    apply CenteredString.hom_ext
    intro j

    change Fin 1 at j
    rw [Subsingleton.elim j 0]
    exact Fin.ext (i.first rfl _ rfl)
  subst i
  exact SplitDiagram.mergeAt_BC a c h.segal rig col

theorem freeEdgeCriterion : FreeEdgeCriterion (cocone c) (liftsToSegalRep c h) := by
  apply freeEdgeCriterion_universalAtEdge
  intro p q E
  let a := PathColor.SingleEdge.literal q p
  exact (edgeCocone c E a (consume p q)).universalAtEdge
    (edgeCocone_bc c h E a rig col (consume p q)) (splitCenter_weakEq c h E a)

theorem isDerivedEquivalence : (cocone c).IsDerivedEquivalence :=
  isDerivedEquivalence_of_freeEdgeCriterion _ (liftsToSegalRep c h)
    (DoubledAlgebra.segal h.paths) h.segal.moduleDiagram
    (fun {_ _} => (DGCat.generates_res_iff (cocone c).leg).mp
      (((BarGluing.cocone_test c h.segal rig).mp col).1))
    (freeEdgeCriterion c h rig col)

end CyclicModule

namespace CyclicModule

def restrictionData {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
    (c : X.barDiagram ⟶ (const _).obj Z) : CoconeRestriction DoubledAlgebra.pathRepFunctor c where
  raw := (cocone c).raw
  atBare := (cocone c).evalIso

variable [BarGluing.HasBarGluing]

def coconeRestrictions : CoconeRestrictions DoubledAlgebra.pathRepFunctor where
  restrict := restrictionData
  change {_ _ _ _ _ _ _} _ {_ _ _} h := change h
  valid := liftsToSegalRep
  regular {_ _ _ c} h := isDerivedEquivalence c h

theorem coconeRestrictions_compatibleAction : coconeRestrictions.CompatibleAction :=
  fun {_ _ _} c {_ _ _ _} b w {_} h E p => realizes_edgeAction c E _ b w h p

end CyclicModule

end

end OAI.CategoryTheory.DG.CenteredDiagram
