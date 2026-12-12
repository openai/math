import OAI.CategoryTheory.DG.CoconeRestriction
import OAI.CategoryTheory.DG.CyclicCocones
import OAI.CategoryTheory.DG.DGCat.CofibrantBaseChange
import OAI.CategoryTheory.DG.DerivedCocartesian
import OAI.CategoryTheory.DG.ExactModuleFunctors
import OAI.CategoryTheory.DG.SingleEdgeLifts

/-!
Evaluation on a doubled edge identifies the induced action and the universal arrows of a lifted
cocone.
-/

namespace OAI.CategoryTheory.DG.CenteredDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift TotalRepOver

section

open GrassmannH

lemma mapFiber_transportH {X Y : TotalRep} (f : X ⟶ Y) {a : X.base.Obj} {b : Y.base.Obj}
    (e : f.base.obj a = b) (p : FiberH X a) :
    arrow (TotalRep.mapFiber f e) p = transportH f e p := by subst e; rfl

variable {V : Type} {B : AlgebraDiagram V DG.DGCat} {K : AlgebraRep B} {F : ModuleDiagram B}
  {Z : DG.DGCat}
  {x : VertexString V} {i : (B.obj x).Obj} {u : (F.atVertex x.finalColor).Obj}
    {v : (F.atVertex x.initial).Obj}

lemma realizesAction_act (C : ModuleCocone K F Z) (E : DGModule Z)
    (s : F.ActionInput x i u v) (a : K.HElement x i)
    (ν : GrassmannHomH Z ((C.leg _).obj u) ((C.leg _).obj v))

    (lift : ∀ h : (C.raw.obj E).HElement _ u,
      ∃ b : FiberH ((C.raw.obj E).total.obj x) s.entry,
        @transportH ((C.raw.obj E).total.obj x)
          (K.total.obj x ⊗ (C.raw.obj E).total.obj (.one x.finalColor))
          s.entry (Prod.mk i u) ((C.raw.obj E).total.split (.finish x)) s.split b =
          GrassmannH.pair a h ∧
        C.toFiberH E v (@transportH ((C.raw.obj E).total.obj x)
          ((C.raw.obj E).total.obj (.one x.initial)) s.entry v
          ((C.raw.obj E).total.map (.toInitial x)) s.actEdge b) =
          act E ν (C.toFiberH E u h))
    (p : C.FiberH E u) :
    C.RealizesAction E s a p (act E ν p) := by
  obtain ⟨b, e, g⟩ := lift (C.ofFiberH E u p)
  refine ⟨b,
    (mapFiber_transportH ((C.raw.obj E).total.split (.finish x)) (b := Prod.mk i u) s.split b).trans e,
    (mapFiber_transportH ((C.raw.obj E).total.map (.toInitial x)) (b := v) s.actEdge b).trans ?_⟩
  rw [C.toFiberH_ofFiberH] at g
  rw [← g, C.ofFiberH_toFiberH]

end

/-! ## The edge identities, for any module lift -/

@[elab_without_expected_type]
def rebase {D J : TotalRep} (i : D ⟶ J)
    (u : D.base ⟶ J.base) (e : i.base = u) : D ⟶ J :=
  mkHomOver D.rep J.rep u (homOver u i e)

lemma rebase_eq {D J : TotalRep} (i : D ⟶ J)
    (u : D.base ⟶ J.base) (e : i.base = u) : CenteredDiagram.rebase i u e = i :=
  mkHomOver_homOver u i e

section
open Edge

variable {V : Type} {m : Bool} {A : PathColor.Diagram V}
  {M : CenteredString m V ⥤ DG.DGCat} {H : DoubledAlgebra.AlgebraLift A}
  {S : ModuleData (DoubledAlgebra.algebraData A) M}

theorem ModuleLift.contract_splitCenter (N : ModuleLift H S) (a : PathColor.SingleEdge V) :
    N.bicartesianLift.total.map (Edge.contract m a) ≫
      N.total.splitData.split (centerObj_finish m a.tgt) =
    N.total.splitData.split (edgeObj_finish m a) ≫ ((H.representableLift a).stackMap ⊗ₘ 𝟙 _) := by
  rw [N.total.splitData.nat (contract_fits m a), N.bicartesianLift.total.map_id, H.contract a]

theorem ModuleLift.insertCenter_splitCenter (N : ModuleLift H S) (a : PathColor.SingleEdge V) :
    N.bicartesianLift.total.map (insertCenter m a.tgt) ≫
      N.total.splitData.split (centerObj_finish m a.tgt) =
    (λ_ _).inv ≫ ((H.representableLift a).unit ⊗ₘ 𝟙 _) := by
  have unit : H.total.unitData.unit a.tgt ≫ (H.representableLift a).unit =
      H.bicartesianLift.total.map (insertCenter false a.tgt) := IsIso.hom_inv_id_assoc _ _
  erw [N.total.splitData.nat (insertCenter_fits m a.tgt), N.bicartesianLift.total.map_id,
    ← N.total.start (vertexObj_start m a.tgt),
    tensorHom_id, tensorHom_id, Category.assoc, ← comp_whiskerRight, unit]

def ModuleLift.edgeLift (N : ModuleLift H S) (a : PathColor.SingleEdge V)
    (unit : M.obj (vertexObj m a.tgt) ⟶ M.obj (centerObj m a.tgt))
    (stack : M.obj (edgeObj m a) ⟶ M.obj (centerObj m a.tgt))
    (cut : M.obj (centerObj m a.tgt) ⟶ (a.pointedTarget A).tgt ⊗ M.obj (vertexObj m a.tgt))
    (u : M.map (insertCenter m a.tgt) = unit) (p : M.map (contract m a) = stack)
    (c : S.splitData.split (centerObj_finish m a.tgt) = cut) :
    EdgeLift (H.representableLift a)
      (N.bicartesianLift.total.obj (edgeObj m a)) (N.bicartesianLift.total.obj (centerObj m a.tgt))
      (N.bicartesianLift.total.obj (vertexObj m a.tgt)) where
  insertCenter := CenteredDiagram.rebase (N.bicartesianLift.total.map (insertCenter m a.tgt)) unit u
  contract := CenteredDiagram.rebase (N.bicartesianLift.total.map (contract m a)) stack p
  splitCenter := CenteredDiagram.rebase (N.total.splitData.split (centerObj_finish m a.tgt)) cut c
  split := N.total.splitData.split (edgeObj_finish m a)
  cocartesian := by rw [CenteredDiagram.rebase_eq]; exact N.bicartesianLift.insertCenter a.tgt
  cartesian := by rw [CenteredDiagram.rebase_eq]; exact N.bicartesianLift.contract a
  insertCenter_splitCenter := by rw [CenteredDiagram.rebase_eq,CenteredDiagram.rebase_eq]; exact N.insertCenter_splitCenter a
  contract_splitCenter := by rw [CenteredDiagram.rebase_eq,CenteredDiagram.rebase_eq]; exact N.contract_splitCenter a

end

namespace CyclicModule

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
  (c : X.barDiagram ⟶ (const _).obj Z) (E : DGModule Z) (a : PathColor.SingleEdge s.Node)

open Edge

abbrev lift := (coconeLift c E).moduleLift

abbrev edge : TotalRep := (CyclicModule.lift c E).bicartesianLift.total.obj (edgeObj true a)

abbrev vertexObj (p : s.Node) : TotalRep :=
  (CyclicModule.lift c E).bicartesianLift.total.obj (Edge.vertexObj true p)

abbrev centerObj (p : s.Node) : TotalRep :=
  (CyclicModule.lift c E).bicartesianLift.total.obj (Edge.centerObj true p)

def edgeLift : EdgeLift ((DoubledAlgebra.algebraLift X.paths).representableLift a)
    (edge c E a) (CyclicModule.centerObj c E a.tgt) (CyclicModule.vertexObj c E a.tgt) :=
  (CyclicModule.lift c E).edgeLift a (X.insertUnit a.tgt) (X.mergeAt a) (X.loopSplit a.tgt)
    (map_insertCenter c a.tgt) (map_contract c a) (splitCenter c a.tgt)

theorem edgeLift_insertCenter :
    (edgeLift c E a).insertCenter = (CyclicModule.lift c E).bicartesianLift.total.map
      (insertCenter true a.tgt) :=
  CenteredDiagram.rebase_eq ((CyclicModule.lift c E).bicartesianLift.total.map
      (insertCenter true a.tgt)) (X.insertUnit a.tgt) (map_insertCenter c a.tgt)

theorem edgeLift_contract :
    (edgeLift c E a).contract = (CyclicModule.lift c E).bicartesianLift.total.map
      (contract true a) :=
  CenteredDiagram.rebase_eq ((CyclicModule.lift c E).bicartesianLift.total.map (contract true a))
    (X.mergeAt a) (map_contract c a)

def edgeCocone (i : edgeObj true a ⟶ Edge.vertexObj true a.src) :
    EdgeCocone (edgeLift c E a) (CyclicModule.vertexObj c E a.src) (ofRep E) where
  action := (CyclicModule.lift c E).bicartesianLift.total.map i
  target := (coconeLift c E).totalLeg (Edge.vertexObj true a.tgt)
  source := (coconeLift c E).totalLeg (Edge.vertexObj true a.src)
  close := (coconeLift c E).totalLeg (Edge.centerObj true a.tgt)
  insertCenter := by rw [edgeLift_insertCenter]; exact (coconeLift c E).totalLeg_nat (insertCenter true a.tgt)
  contract := by
    rw [edgeLift_contract]
    exact ((coconeLift c E).totalLeg_nat (contract true a)).trans
      ((coconeLift c E).totalLeg_nat i).symm
  cartesian_target := (coconeLift c E).cartesian_totalLeg a.tgt
  cartesian_source := (coconeLift c E).cartesian_totalLeg a.src

theorem realizes_edgeAction {x : (a.pointedTarget X.paths).src.Obj}
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    (b : X.moduleDiagram.ActionInput a.vertexString x u v)
      (w : (a.pointedTarget X.paths).PointedHom x)
    {ν} (h : SplitDiagram.InLoopImage c b w ν) (p : (cocone c).FiberH E u) :
    (cocone c).RealizesAction E b ((DoubledAlgebra.algebraLift X.paths).classEquiv a x w) p
      (GrassmannH.act E ν p) := by
  obtain ⟨g, l, t⟩ := h
  refine realizesAction_act (x := a.vertexString) (i := x) (u := u) (v := v)
    (cocone c) E b ((DoubledAlgebra.algebraLift X.paths).classEquiv a x w) ν ?_ p
  exact (edgeCocone c E a (toInitial a)).realizes_edgeAction
    (d := b.entry) (x := x) (u := u) (v := v) b.split b.actEdge w g ν l t

end CyclicModule

open DGModule hiding assoc

variable {D J L R T S Z : TotalRep}

open TotalRep (DerivedCocartesian)

theorem fiberQuasi_iso {p : D ⟶ J} (a : FiberQuasi p) : IsIso (ho p.hom) :=
  let i := WeakEq.isoHo (show WeakEq p.hom from a)
  show IsIso i.hom from inferInstance

/-- The derived `BeckChevalley` square transfers a push. -/
theorem derivedCocartesian_bc {p : D ⟶ L} {g : L ⟶ Z} {q : D ⟶ S} {h : S ⟶ Z}
    (e : p ≫ g = q ≫ h)
    (bc : BeckChevalley p.base q.base g.base h.base)
    (a : FiberQuasi p) (b : FiberQuasi h) (d : DerivedCocartesian g) :
    DerivedCocartesian q := by
  have := fiberQuasi_iso a
  have := fiberQuasi_iso b
  have m := (bc.exact d).pre (ho p.hom)

  have n : UniversalArrow (derivedRestrict q.base)
      (ho q.hom ≫ derivedRestrict q.base (ho h.hom)) := by
    rw [derivedRestrict_ho, ← ho_comp,
      CoconeLift.swap (G := D.rep) (J := Z.rep)
        (a := q.base ≫ h.base) (b := p.base ≫ g.base)
        (i := q.hom ≫ (pull q.base).map h.hom)
        (k := p.hom ≫ (pull p.base).map g.hom) bc.sq.w e.symm,
      Category.assoc, ho_comp, ← square_ho]
    exact m
  have t := n.post (inv (ho h.hom))
  erw [Category.assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id] at t
  exact t

variable {f : PointedTarget} {P : DGModule f.src} {Q : DGModule f.tgt}
    {s : RepresentableLift f P Q} {r : EdgeLift s R L T} {B : DGModule T.base}

namespace EdgeCocone

open EdgeLift

private lemma transport {A J : DG.DGCat} (g : A ⟶ J)
    {U V D X : DGModule A} {Y : DGModule J}
    (j : Ho.of U ≅ Ho.of D) (t : Ho.of V ≅ Ho.of X)
    (w : DerivedHom U V) (h : DerivedHom D X) (k : DerivedHom V (restrict g Y))
    (e : w ≫ t.hom = j.hom ≫ h)
    (u : UniversalArrow (derivedRestrict g) (w ≫ k)) :
    UniversalArrow (derivedRestrict g) (h ≫ t.inv ≫ k) := by
  have p : j.inv ≫ w = h ≫ t.inv := by
    rw [← cancel_mono t.hom, Category.assoc, e, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, comp_id]
  rw [← Category.assoc, ← p, Category.assoc]
  exact u.pre _

/-- The local freeness test, with hypotheses on a shadow at B. -/
theorem universalArrow
    (C : EdgeCocone r S Z)
    (bc : BeckChevalley r.contract.base C.action.base C.close.base C.source.base)
    (u : B ⟶ T.rep) (d : DerivedCocartesian (into T u ≫ C.target))
    (bright : FiberQuasi r.split)
    (H : ComparisonData r B) (shadow : WeakEq H.split) (push : DerivedCocartesian
        (r.insertCenterLift B)) :
    UniversalArrow (derivedRestrict C.action.base)
      (derivedTensorPull r.split.base P (ho u) ≫
        (WeakEq.isoHo (show WeakEq r.split.hom from bright)).inv ≫ ho C.action.hom) := by
  obtain ⟨v, w, i, k, m⟩ := H.transfer u

  have loop : DerivedCocartesian (into L v ≫ C.close) := by
    apply (push.right _).mp
    rw [← Category.assoc, i, Category.assoc, C.insertCenter]
    exact d

  have edge_sq :
      r.contractLift B ≫ (into L v ≫ C.close) =
      (into R w ≫ C.action) ≫ C.source := by
    rw [← Category.assoc, k, Category.assoc, C.contract, Category.assoc]
  have step : UniversalArrow (derivedRestrict C.action.base) (ho w ≫ ho C.action.hom) := by
    rw [← ho_comp]
    exact derivedCocartesian_bc edge_sq bc (.ofCartesian (r.cartesian_restriction B))
      (.ofCartesian C.cartesian_source) loop

  let j := WeakEq.isoHo shadow
  let t := WeakEq.isoHo (show WeakEq r.split.hom from bright)
  have peel : ho w ≫ t.hom = j.hom ≫ derivedTensorPull r.split.base P (ho u) := by
    rw [derivedTensorPull_ho]
    change ho w ≫ ho r.split.hom = ho H.split ≫ _
    rw [← ho_comp, ← ho_comp]
    exact congrArg ho ((TotalRep.tensorArrow_sq P r.split.base H.split r.split.hom w u).mp ⟨m.symm⟩)
  exact transport C.action.base j t (ho w)
    (derivedTensorPull r.split.base P (ho u)) (ho C.action.hom) peel step

end EdgeCocone

theorem derivedCocartesian_representableLift (s : RepresentableLift f P Q) :
    DerivedCocartesian s.unit :=
  DerivedCocartesian.of_cocartesian s.cocartesian (projCof_corep (A := 𝟙_ DG.DGCat) ())

variable {V : Type} {m : Bool}
  {A : CenteredString false V ⥤ DG.DGCat} {M : CenteredString m V ⥤ DG.DGCat}
  {F : AlgebraData A}

theorem BicartesianLift.derivedCocartesian (U : BicartesianLift M) (g : CofibrationOnCenters M) {x}
    (e : CenteredString.CanPush x) :
    DerivedCocartesian (U.total.map (CenteredString.pushStep e)) :=
  DerivedCocartesian.of_cocartesian_homotopical (U.cocartesian_e e) (DGCat.homotopical_push_cof
      (g e))

open RepLift.CenteredString in
theorem SplitLift.fiberQuasi {r : SplitData A M} {U : BicartesianLift A} {N : BicartesianLift M}
    {pole : UnitData U.total} {t : SplitLift r U N}
    (a : CofibrationOnCenters A) (b : r.SegalWithCenterCofibrations) (unit : t.total.Start pole)
    {x l d} (p : Split x l d) :
    FiberQuasi (t.total.split p) := by
  induction l using (recursion false V).ind generalizing x with
  | base h =>
    obtain ⟨v, rfl⟩ := start_eq h
    have pd := p.eq_remainder_of_base h
    subst x
    apply (FiberQuasi.ofIso
      (MonoidalCategory.whiskerRight (pole.unit v) (N.total.obj d))).cancel
    rw [unit p]
    exact .ofIso _
  | c h ih =>
    apply (FiberQuasi.ofCartesian (U.whisk_cartesian h (N.total.obj d))).cancel
    rw [← t.total.nat_left (p.fits_c h)]
    exact (FiberQuasi.ofCartesian (N.cartesian_c _)).comp (ih _)
  | e h ih =>
    have sq := t.total.nat (p.fits_e h)
    rw [N.total.map_id] at sq
    exact FiberQuasi.of_square_right sq (N.derivedCocartesian b.cofibrationOnCenters _)
      ((U.derivedCocartesian a _).tensor (DerivedCocartesian.id _))
      (b.segal (p.src h)) (b.segal p) (ih (p.src h))

theorem AlgebraLift.segal (H : AlgebraLift F) (h : F.splitData.SegalWithCenterCofibrations) :
    H.algebraRep.Segal :=
  fun _ _ _ p => SplitLift.fiberQuasi h.cofibrationOnCenters h H.start (.of_vertexString _ _ p)

theorem ModuleLift.segal {H : AlgebraLift F} {s : ModuleData F M} (N : ModuleLift H s)
    (a : CofibrationOnCenters A) (b : s.splitData.SegalWithCenterCofibrations) :
      N.moduleRep.Segal :=
  fun _ _ _ p => SplitLift.fiberQuasi a b N.start (.of_vertexString _ _ p)

theorem EdgeLift.ComparisonData.weakEq (H : ComparisonData r B)
    (w : WeakEq r.splitCenter.base) (d : DerivedCocartesian (r.insertCenterLift B)) :
    WeakEq H.split := by
  have lo : FiberQuasi (TotalRep.tensorArrow r.splitCenter.base H.splitCenter) :=
    FiberQuasi.of_square_right H.insertCenter d ((derivedCocartesian_representableLift s).tensor (DerivedCocartesian.id _))
      (WeakEq.iso (forgetRep.map (λ_ (ofRep B)).inv)) w (.ofIso _)
  change FiberQuasi (TotalRep.tensorArrow r.split.base H.split)
  apply ((FiberQuasi.ofCartesian s.cartesian).tensor (FiberQuasi.ofIso (𝟙 (ofRep B)))).cancel
  rw [← H.contract]
  exact (FiberQuasi.ofCartesian (r.cartesian_restriction B)).comp lo

theorem EdgeCocone.universalArrow_hp
    (C : EdgeCocone r S Z)
    (bc : BeckChevalley r.contract.base C.action.base C.close.base C.source.base)
    (hp : ProjectivelyCofibrant B)
    (u : B ⟶ T.rep) (d : DerivedCocartesian (EdgeLift.into T u ≫ C.target))
    (bright : FiberQuasi r.split)
    (w : WeakEq r.splitCenter.base) :
    UniversalArrow (derivedRestrict C.action.base)
      (derivedTensorPull r.split.base P (ho u) ≫
        (WeakEq.isoHo (show WeakEq r.split.hom from bright)).inv ≫ ho C.action.hom) := by
  obtain ⟨H⟩ := r.comparisonData B
  have push : DerivedCocartesian (r.insertCenterLift B) := hp.universalArrow r.insertCenter.base
  exact C.universalArrow bc u d bright H (H.weakEq w push) push

namespace DoubledAlgebra

theorem segal {X : PathColor.Diagram V} (h : X.SegalCof) : (algebraRep X).Segal :=
  (algebraLift X).segal (segalWithCenterCofibrations h)

def pathRepFunctor : PathRepFunctor where
  make := algebraRep
  map := map
  id := map_refl
  comp := map_comp
  segal := segal
  quasi {_ _ _ X Y} h h' u w := AlgebraLift.quasi (H := algebraLift X) (H' := algebraLift Y)
    (segal h) (segal h') u (fun a => (w a.pointedCospan.tgt).1)
  homologyEquiv X := (algebraLift X).classEquiv
  homologyEquiv_nat {_ _ _ X Y} u a := (algebraLift X).classEquiv_nat (algebraLift Y) a u

end DoubledAlgebra

end

end OAI.CategoryTheory.DG.CenteredDiagram
