import OAI.CategoryTheory.DG.LabelLifting
import OAI.CategoryTheory.DG.SeamSubstitution
import OAI.Geometry.Skein.CylinderAttachments

/-!
A lift of a marked cohomology class through a diagonal comparison determines its action under
transposition.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.BarGluing.BundledGrassmannHom
open _root_.CategoryTheory MonoidalCategory

private lemma unit_seed :
    GrassmannH.ident (𝟙_ DG.DGCat) () = GrassmannH.unitVec :=
  (GrassmannH.represents_one (BigradedDG.Morita.IndexedCategory.ofCategory (𝟙_ DG.DGCat)) ()).unique
    GrassmannH.represents_unitVec

variable {A B : DG.DGCat}

private lemma right_inv (u : BundledGrassmannHom A) :
    u.map (ρ_ A).inv = u.pair (one (A := 𝟙_ DG.DGCat) ()) := by
  have l : (u.pair (one (A := 𝟙_ DG.DGCat) ())).map (ρ_ A).hom = u :=
    by
      have h :
          GrassmannH.arrow (ρ_ ((BigradedDG.Morita.IndexedCategory.ofCategory A).homComplex u.src
                u.dst)).hom
          (GrassmannH.pair u.val (GrassmannH.ident (𝟙_ DG.DGCat) ())) = u.val :=
        unit_seed.symm ▸ GrassmannH.arrow_rightUnitor u.val
      exact congrArg put h
  nth_rw 1 [← l]
  rw [← map_comp, Iso.hom_inv_id, map_id]

private lemma right_map (u : BundledGrassmannHom A) (i : B.Obj) :
    u.map (DGCat.rightPt A i) = u.pair (one i) := by
  rw [DGCat.rightPt, map_comp, right_inv, map_pair, map_one, map_id]
  rfl

lemma val_heq {u v : BundledGrassmannHom A} (e : u = v) : HEq u.val v.val := by cases e; rfl

variable {i j : A.Obj} {x y : B.Obj}

private lemma heq_put
    {i' j' : A.Obj}
    (u : GrassmannHomH A i j) (v : GrassmannHomH A i' j') (e : put u = put v) :
    HEq u v :=
  val_heq e

private lemma heq_put_cast
    {i' j' : A.Obj} {X : Type}
    (e : X = GrassmannHomH A i' j')
    (u : GrassmannHomH A i j) (v : X) (h : put u = put (cast e v)) :
    HEq u v := by subst X; exact heq_put u v h

private lemma cast_type :
    GrassmannH ((BigradedDG.Morita.IndexedCategory.ofCategory A).homComplex i j ⊗
        (BigradedDG.Morita.IndexedCategory.ofCategory B).homComplex x y) =
      GrassmannHomH (A ⊗ B) (i, x) (j, y) :=
  congrArg GrassmannH (show _ = (BigradedDG.Morita.IndexedCategory.ofCategory (A ⊗ B)).homComplex
      (i, x) (j, y) from rfl)

private lemma heq_tensor_of_map_eq_pair
    {P : DG.DGCat} {k m : P.Obj} (u : GrassmannHomH A i j) (v : GrassmannHomH B x y)
    (f : P ⟶ A ⊗ B) (t : GrassmannHomH P k m)
    (e : (put t).map f = (put u).pair (put v)) :
    HEq (GrassmannH.via f t) (GrassmannH.pair u v) := by
  let p := GrassmannH.pair u v
  exact heq_put_cast cast_type (GrassmannH.via f t) p e

lemma map_at (g : A ⟶ B) (d : GrassmannHomH A i j)
    (hx : g.obj i = x) (hy : g.obj j = y) :
    (put d).map g = put (GrassmannH.arrow (DGCat.on g hx hy) d) := by
  subst x y
  rfl

lemma bundledDGHom_degree (g : A ⟶ B) (w : DGHom A i j) :
    (plain w).map g = put (GrassmannH.pure ((BundledDGHom.put w).map g).val) :=
  congrArg put (GrassmannH.map_pure ..)

end CategoryTheory.DG.BarGluing.BundledGrassmannHom

/-! ## The paired lift -/

namespace CategoryTheory.DG.SplitDiagram
open _root_.CategoryTheory BarGluing BarGluing.BundledGrassmannHom
open VertexString PathColor.SingleEdge

open MonoidalCategory

private lemma lift_hom_of_square
    {P R U Z : DG.DGCat} {i j : P.Obj} (w : GrassmannHomH P i j)
    (g : P ⟶ R) {x y : R.Obj} (seed : g.obj i = x) (stack : g.obj j = y)
    (l : R ⟶ P ⊗ U) (u : U.Obj) (loft : g ≫ l = DGCat.rightPt _ u)
    (h : R ⟶ Z) {k m : Z.Obj} (beg : h.obj x = k) (fin : h.obj y = m) :
    ∃ ν : GrassmannHomH Z k m,
      (∃ d : GrassmannHomH R x y, HEq (GrassmannH.via l d) (GrassmannH.pair w
            (GrassmannH.ident U u)) ∧
        HEq (GrassmannH.via h d) ν) ∧ put ν = (put w).map (g ≫ h) := by
  subst k m x y
  exact ⟨_, ⟨GrassmannH.via g w,
    (heq_tensor_of_map_eq_pair w (GrassmannH.ident U u) l (GrassmannH.via g w)) (show ((put w).map g).map l = (put w).pair (BundledGrassmannHom.one u) from
      by rw [← BundledGrassmannHom.map_comp, loft, right_map]), .rfl⟩,
      (BundledGrassmannHom.map_comp (put w) g h).symm⟩

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
    {a : PathColor.SingleEdge s.Node} {x : (a.pointedTarget X.paths).src.Obj}
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    {Z : DG.DGCat} (c : X.barDiagram ⟶ (Functor.const _).obj Z)
    (b : X.moduleDiagram.ActionInput a.vertexString x u v)
      (w : (a.pointedTarget X.paths).PointedHom x)
    {g : (a.pointedTarget X.paths).tgt ⟶ X.barDiagram.obj (loop a.tgt)}

lemma inLoopImage_of_lift
    (loft : g ≫ X.loopSplit a.tgt = DGCat.rightPt _ u)
    (seed : g.obj (a.pointedTarget X.paths).basepoint = (X.insertUnit a.tgt).obj u)
    (stack : g.obj ((a.pointedTarget X.paths).arrow.obj x) = (X.mergeAt a).obj b.entry) :
    ∃ ν, InLoopImage c b w ν ∧ put ν = (put w).map (g ≫ c.app (loop a.tgt)) :=
  lift_hom_of_square w g seed stack (X.loopSplit a.tgt) u loft (c.app (loop a.tgt))
    (insertUnit_obj c a.tgt u) (mergeAt_obj c b)

end CategoryTheory.DG.SplitDiagram

namespace CategoryTheory.DG
open _root_.CategoryTheory BarGluing

def DiagonalComparison.LiftsClass {V : Type} {K : PathRepFunctor} {X : PathColor.Diagram V}
    {e : V → ℤ}
    {A : AlgebraDiagram V DG.DGCat} (G : DiagonalComparison ((K.make X).twist e) A)
    (a : PathColor.SingleEdge V)
    {Q : DG.DGCat} (mark : (a.pointedTarget X).src ⟶ Q) (both : Q.Obj)
    {i j : (A.obj a.vertexString).Obj} (d : GrassmannHomH (A.obj a.vertexString) i j)
    {U : DG.DGCat} (bank : (a.pointedTarget X).tgt ⟶ U) (p : BundledGrassmannHom U) : Prop :=
  ∀ x, mark.obj x = both →
    ∃ w : (a.pointedTarget X).PointedHom x,
      HEq (G.path.transportH (x := a.vertexString) (i := x) (AlgebraRep.shiftH e
            (K.homologyEquiv X a x w))) d ∧
      (BundledGrassmannHom.put w).map bank = p

end CategoryTheory.DG

namespace Geometry.Skein.PairingDescent.ActionDiagram
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.BarGluing.BundledGrassmannHom _root_.CategoryTheory

variable {D : ColorQuiver} (P : ActionDiagram D) (K : PathRepFunctor)
    {k : D.Index} {X : PathColor.Diagram (D.Colors k)}
    (c : PathColor.DiagramMap id X (P.pairedDiagram.obj k)) (hc : (K.map c).Quasi)
    (p : P.DescendedAction K) {a : PathColor.SingleEdge (D.Colors k)}

lemma preserves_restricted
    (b : P.pairedDiagram.Source k a)
    (m' : P.pairedDiagram.PointedHom k a b) (d' : (P.pairedAction k).Pairing a b)
    (shine : EvaluatesPair p k a b m' d')
    (bland : IsEqToHom (c.compositionMap a).tgt)
    {i j : ((P.actionDiagram.obj k).obj a.vertexString).Obj}
    {d : GrassmannHomH ((P.actionDiagram.obj k).obj a.vertexString) i j}
    {fee : BundledGrassmannHom (a.pointedTarget (P.pairedDiagram.obj k)).tgt}
    (rel : HEq d' d) (he : put m' = fee) :
    ((P.restricted K c hc).diagonalComparison p).LiftsClass a (c.compositionMap a).src b d
      (c.compositionMap a).tgt fee := by
  intro x hx
  obtain ⟨w, hw⟩ := exists_heq_of_trivial (c.compositionMap a) bland hx m'
  obtain ⟨d₀, hd, rc⟩ := eval_restricted P K c hc p hx bland hw shine
  have flow : HEq _ d₀ := rc
  have send : (c.compositionMap a).send hx w = m' :=
    eq_of_heq ((send_trivial (c.compositionMap a) bland hx w).symm.trans hw)
  have bolt : (put w).map (c.compositionMap a).tgt = put ((c.compositionMap a).send hx w) :=
    map_at _ w (c.compositionMap a).preservesPoint ((c.compositionMap a).dst hx)
  exact ⟨w, flow.trans (hd.trans rel), by rw [bolt, send, he]⟩

end Geometry.Skein.PairingDescent.ActionDiagram

namespace CategoryTheory.DG
open _root_.CategoryTheory BarGluing BarGluing.BundledGrassmannHom PathColor.SingleEdge

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
    (c : X.barDiagram ⟶ (Functor.const _).obj Z)
    {K : PathRepFunctor} (C : CoconeRestrictions K)
    {A : AlgebraDiagram s.Node DG.DGCat} {L R : ModuleDiagram A} {e : s.Node → ℤ}
    (G : DiagonalComparison ((X.algebraRep K).twist e) A)
    (split : ModuleDiagram.Map G.pair X.moduleDiagram (R.tensor L.op))
    (a : PathColor.SingleEdge s.Node)
    {na wa : (A.obj a.vertexString).Obj}
    {rs : (R.atVertex a.tgt).Obj} {re : (R.atVertex a.src).Obj}
    {ls : (L.atVertex a.tgt).Obj} {le : (L.atVertex a.src).Obj}
    (r : R.ActionInput a.vertexString na rs re) (l : L.ActionInput a.vertexString wa ls le)
    (d : GrassmannHomH (A.obj a.vertexString) wa na)
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    {Q U : DG.DGCat} {mark : (a.pointedTarget X.paths).src ⟶ Q} {both : Q.Obj}
    {socket : (a.pointedTarget X.paths).tgt ⟶ X.barDiagram.obj (loop a.tgt)}
    {bank : (a.pointedTarget X.paths).tgt ⟶ U} {p : BundledGrassmannHom U} (queue : U ⟶ Z)

lemma Transposition.realizesAction_of_hits (sound : C.CompatibleAction)
    (hit : X.HasCompatibleLift a u v (split.app a.vertexString) (r.entry, l.entry) mark both socket)
    (whistle : G.LiftsClass a mark both d bank p)
    (loft : socket ≫ X.loopSplit a.tgt = DGCat.rightPt _ u)
    (route : socket ≫ c.app (loop a.tgt) = bank ≫ queue)
    {i j : Z.Obj} {price : GrassmannHomH Z i j} (pay : p.map queue = put price) :
    (Transposition.mk (C.coaction c) G split).RealizesAction a.vertexString r l d u v price := by
  obtain ⟨x, b, matched, mark_x, seed, stack⟩ := hit
  obtain ⟨w, wire, fee⟩ := whistle x mark_x
  obtain ⟨ν, lobbed, bolt⟩ := SplitDiagram.inLoopImage_of_lift c b w loft seed stack
  refine ⟨x, b, K.homologyEquiv X.paths a x w, ν, matched, wire, sound c b w lobbed, ?_⟩
  rw [route, map_comp, fee, pay] at bolt
  exact val_heq bolt

end CategoryTheory.DG

end

end OAI
