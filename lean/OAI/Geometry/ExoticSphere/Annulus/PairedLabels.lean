import OAI.Geometry.ExoticSphere.Annulus.MeridianSplit
import OAI.Geometry.Skein.Collar.CohomologyComparison
import OAI.Geometry.Skein.CollarRescaling

/-!
Paired labels compare the original chamber with its split meridian and track their left and right
actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}

variable (E) in
@[ext] structure PairedLabel (p q : SurfacePoints .bare Y) where
  chamber : MarkedObject E (chamber p q)
  action : MarkedObject E (intervalColor p q)
  mirror : (asAction p q).obj chamber.wire = action.wire

namespace PairedLabel

def left (i : MarkedObject E (intervalColor p q)) (j : PairedLabel E q r)
    (u : SideAttachment true) :
    PairedLabel E p r where
  chamber := (meridianSplit Y).actLeft i j.chamber u
  action := i.two (stackUnaryExpression p q r (entry u)) j.action
  mirror := (east_chain u i.wire j.chamber.wire).trans (congrArg _ j.mirror)

def right (i : MarkedObject E (intervalColor q r)) (j : PairedLabel E p q)
    (u : SideAttachment false) :
    PairedLabel E p r where
  chamber := (meridianSplit Y).actRight i j.chamber u
  action := j.action.two (stackUnaryExpression p q r (exit u)) i
  mirror := (west_chain u i.wire j.chamber.wire).trans
    (congrArg (fun z => (stackUnaryExpression p q r (exit u)).two.obj z i.wire) j.mirror)

private lemma slots_eq {b} (u : SideAttachment b) :
    slot Y (outerStrip u) = (meridianSplit Y).cylinderInclusion u ∧
    slot Y (middleStrip u) = (meridianSplit Y).interiorShift u :=
  have h :
      (meridianSplit Y).InsertsCylinder u ((meridianSplit Y).cylinderInclusion u)
        ((meridianSplit Y).interiorShift u) :=
    ⟨rfl, (meridianSplit Y).interiorShift_reparametrizes u⟩
  ⟨(slot_decomposition u h).1.symm, (slot_decomposition u h).2.symm⟩

variable {Z : Type}

lemma left_steps (i : MarkedObject E (intervalColor p q)) (j : PairedLabel E q r)
    (u : SideAttachment true) (n) (f : _ → Z) :
    Expression.restrictionsAlong (j.left i u).action.closedExpression n f =
      Expression.restrictionsAlong i.closedExpression n (f ∘ (meridianSplit Y).cylinderInclusion
          u) ∪
      Expression.restrictionsAlong j.action.closedExpression n
        (f ∘ (meridianSplit Y).interiorShift u) := by
  refine ((stackUnaryExpression p q r (entry u)).steps i.closedExpression j.action.closedExpression
    (stackPlacement ..) rfl (stackPlacement_mem ..) (stackPlacement_mem ..) n f).trans ?_
  rw [stackPlacement_l, stackPlacement_r, ← (slots_eq u).1, ← (slots_eq u).2]
  rfl

lemma right_steps (i : MarkedObject E (intervalColor q r)) (j : PairedLabel E p q)
    (u : SideAttachment false) (n) (f : _ → Z) :
    Expression.restrictionsAlong (j.right i u).action.closedExpression n f =
      Expression.restrictionsAlong i.closedExpression n (f ∘ (meridianSplit Y).cylinderInclusion
          u) ∪
      Expression.restrictionsAlong j.action.closedExpression n
        (f ∘ (meridianSplit Y).interiorShift u) := by
  refine ((stackUnaryExpression p q r (exit u)).steps j.action.closedExpression i.closedExpression
    (stackPlacement ..) rfl (stackPlacement_mem ..) (stackPlacement_mem ..) n f).trans ?_
  rw [stackPlacement_l, stackPlacement_r, ← (slots_eq u).1, ← (slots_eq u).2]
  exact union_comm ..

lemma left_right {s : SurfacePoints .bare Y}
    (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor r s))
      (x : PairedLabel E q r)
    (u : SideAttachment true) (v : SideAttachment false) :
    (x.right b v).left a u = (x.left a u).right b v := by
  refine PairedLabel.ext ((meridianSplit Y).left_right_comm ..)
    (MarkedObject.ext (Expression.ext_steps fun l => ?_))
  simp only [left_steps, right_steps, id_comp]
  rw [(meridianSplit Y).interiorShift_cylinderInclusion u v (by decide),
      (meridianSplit Y).interiorShift_cylinderInclusion v u (by decide),
    (meridianSplit Y).interiorShift_comm u v, union_left_comm]

variable (d : Skein.SeamNormalization.Depth) (x : PairedLabel E p p)
variable (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p))

def shifted := x.left (MarkedObject.identityObject E p) d.offsetInsertion

def mate := x.left b (d.step true)

def below := (x.mate d b).left a (d.quarter.step true)

def above := (x.mate d b).right a (d.step false)

lemma shifted_w :
    (x.shifted d).chamber = Skein.SeamNormalization.CylinderAction.unitImage
      (meridianSplit Y) d x.chamber :=
  (Skein.SeamNormalization.CylinderAction.offsetMap_cross ..).symm

lemma shifted_action_eq_identity (h : x.action = MarkedObject.identityObject E p) :
    (x.shifted d).action = MarkedObject.identityObject E p := by
  refine MarkedObject.ext (Expression.ext_steps fun l => ?_)
  rw [shifted, left_steps, h, MarkedObject.steps_identityObject, MarkedObject.steps_identityObject,
      MarkedObject.steps_identityObject, empty_union]

lemma left_join_eq_below :
    x.left (a.join b Skein.SeamNormalization.offsetPair) d.offsetInsertion = x.below d a b := by
  refine PairedLabel.ext ((Skein.SeamNormalization.CylinderAction.offsetMap_cross ..).symm.trans
      (Skein.SeamNormalization.CylinderAction.offsetMap_end ..))
    (MarkedObject.ext (Expression.ext_steps fun l => ?_))
  let c := meridianSplit Y
  have hl :
      c.cylinderInclusion d.offsetInsertion ∘
        Prod.map id Skein.SeamNormalization.offsetPair.l.bandMap =
      c.cylinderInclusion (d.quarter.step true) :=
    funext fun z => congrArg (fun t => c.slot true (z.1, t)) (d.offsetInsertion_front z.2)
  have hr :
      c.cylinderInclusion d.offsetInsertion ∘
        Prod.map id Skein.SeamNormalization.offsetPair.r.bandMap =
      c.cylinderInclusion (d.step true) :=
    funext fun z => congrArg (fun t => c.slot true (z.1, t)) (d.offsetInsertion_back z.2)
  simp only [below, mate, left_steps, MarkedObject.steps_join, id_comp]
  erw [hl, hr, Skein.SeamNormalization.CylinderAction.small_hatch,
      Skein.SeamNormalization.CylinderAction.small_inset,
      Skein.SeamNormalization.CylinderAction.offsetMap_inset, union_assoc]

lemma fore_eq :
    (meridianSplit Y).cylinderInclusion (d.step true) = Prod.map id d.capFork.l.bandMap := by
  funext ⟨y, t⟩
  refine ((meridianSplit Y).face_slot true y ((d.insertionProfile true).bandMap t)).trans
    ((cylinder_rise_inl y _).trans (Prod.ext rfl (Subtype.ext ?_)))
  change (deep true _).val - 1 = d.leftEnd.f t.val
  rw [deep_true, CollarProfile.bandMap_val, d.insertionProfile_east, d.leftEnd_f]

lemma aft_eq :
    (meridianSplit Y).cylinderInclusion (d.step false) = Prod.map id d.capFork.r.bandMap := by
  funext ⟨y, t⟩
  refine ((meridianSplit Y).face_slot false y ((d.insertionProfile false).bandMap t)).trans
    ((cylinder_rise_inr y _).trans (Prod.ext rfl (Subtype.ext ?_)))
  change -((deep false _).val - 1) = d.rightEnd.f t.val

  rw [deep_false, CollarProfile.bandMap_val, d.insertionProfile_west, d.rightEnd_f]
  ring

lemma above_cap (h : x.action = MarkedObject.identityObject E p) :
    (x.above d a b).action = b.join a d.capFork := by
  refine MarkedObject.ext (Expression.ext_steps fun l => ?_)
  simp only [above, mate, right_steps, left_steps, id_comp, MarkedObject.steps_join]
  erw [h, MarkedObject.steps_identityObject, union_empty,
      (meridianSplit Y).interiorShift_cylinderInclusion _ _ (by decide),
       fore_eq, aft_eq, union_comm]

end PairedLabel
end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

/-! ## Unary comparison squares -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}
open Skein.SpatialAlgebra

variable (F : GlobalDiagram .bare)

section
variable {s t t' u : PhasedSite .bare}

theorem square (f : UnaryOp s t) (g : UnaryOp t u) (f' : UnaryOp s t') (g' : UnaryOp t' u)
    (e : g.embedding.f ∘ f.embedding.f = g'.embedding.f ∘ f'.embedding.f)
    (h : ∀ x, g.obj (f.obj x) = g'.obj (f'.obj x)) :
    Skein.SpatialAlgebra.phasedUnary F f ≫ Skein.SpatialAlgebra.phasedUnary F g =
      Skein.SpatialAlgebra.phasedUnary F f' ≫ Skein.SpatialAlgebra.phasedUnary F g' := by
  erw [← cancel_mono (enterPhasedFiber F u), Category.assoc, Category.assoc,
       phasedUnary_enter, phasedUnary_enter_assoc, phasedUnary_enter F g', phasedUnary_enter_assoc F f',
       ← push_nest, ← push_nest]
  refine congrArg (fun i => enterPhasedFiber F s ≫ push F i)
    (Insertion.unphased_ext (fun _ => e) (funext fun a => ?_))
  exact congrArg PhasedTangle.tangle (h (basedTangle s (unphasedDecoratedTangle _ (a ()))))

theorem triangle (f : UnaryOp s t) (g : UnaryOp t u) (k : UnaryOp s u)
    (e : g.embedding.f ∘ f.embedding.f = k.embedding.f)
    (h : ∀ x, g.obj (f.obj x) = k.obj x) :
    Skein.SpatialAlgebra.phasedUnary F f ≫ Skein.SpatialAlgebra.phasedUnary F g =
      Skein.SpatialAlgebra.phasedUnary F k := by
  erw [← cancel_mono (enterPhasedFiber F u), Category.assoc, phasedUnary_enter,
      phasedUnary_enter_assoc,
       phasedUnary_enter F k, ← push_nest]
  refine congrArg (fun i => enterPhasedFiber F s ≫ push F i)
    (Insertion.unphased_ext (fun _ => e) (funext fun a => ?_))
  exact congrArg PhasedTangle.tangle (h (basedTangle s (unphasedDecoratedTangle _ (a ()))))

theorem unaryMap_comp_id (f : UnaryOp s t) (g : UnaryOp t s)
    (e : g.embedding.f ∘ f.embedding.f = id) (h : ∀ x, g.obj (f.obj x) = x) :
    Skein.SpatialAlgebra.phasedUnary F f ≫ Skein.SpatialAlgebra.phasedUnary F g = 𝟙 _ := by
  erw [← cancel_mono (enterPhasedFiber F s), Category.assoc, Category.id_comp,
       phasedUnary_enter, phasedUnary_enter_assoc, ← push_nest]
  have k :
      Skein.CylinderMovie.nest (Skein.PhasedTangle.phasedUnary g)
        (Skein.PhasedTangle.phasedUnary f) = Skein.CylinderMovie.selfOp _ :=
    Insertion.unphased_ext (fun _ => e) (funext fun a =>
      congrArg PhasedTangle.tangle (h (basedTangle s (unphasedDecoratedTangle _ (a ())))))
  rw [k, push_self, Category.comp_id]

end

def identify (p q : SurfacePoints .bare Y) :
    (phasedFiber F (chamber p q).site).toCategory ≅ (phasedFiber F
        (intervalColor p q).site).toCategory where
  hom := Skein.SpatialAlgebra.phasedUnary F (asAction p q)
  inv := Skein.SpatialAlgebra.phasedUnary F (asChamber p q)
  hom_inv_id := unaryMap_comp_id _ _ _ rfl (chamber_action p q)
  inv_hom_id := unaryMap_comp_id _ _ _ rfl (action_chamber p q)

namespace PairedLabel

lemma east_comp_identify (j : PairedLabel E q r) (p : SurfacePoints .bare Y) (u : SideAttachment true) :
    Skein.SpatialAlgebra.phasedUnary F ((east p q r u).right j.chamber.closedExpression).uno ≫
      (identify F p r).hom =
      Skein.SpatialAlgebra.phasedUnary F ((stackUnaryExpression p q r (entry u)).right
          j.action.closedExpression).uno := by
  apply triangle
  · rw [BinaryExpression.right_e, BinaryExpression.right_e]
    exact east_l ..
  · intro x
    rw [BinaryExpression.right_obj, BinaryExpression.right_obj, east_chain,
        j.chamber.wire_eq, j.action.wire_eq, j.mirror]

lemma identify_left (i : ClosedExpression (intervalColor p q)) (r : SurfacePoints .bare Y)
    (u : SideAttachment true) :
    Skein.SpatialAlgebra.phasedUnary F ((east p q r u).left i).uno ≫ (identify F p r).hom =
      (identify F q r).hom ≫ Skein.SpatialAlgebra.phasedUnary F
        ((stackUnaryExpression p q r (entry u)).left i).uno := by
  apply square
  · rw [BinaryExpression.left_e, BinaryExpression.left_e]
    exact east_r ..
  · intro x
    rw [BinaryExpression.left_obj, BinaryExpression.left_obj]
    exact east_chain ..

lemma west_comp_identify (j : PairedLabel E p q) (r : SurfacePoints .bare Y) (u : SideAttachment false) :
    Skein.SpatialAlgebra.phasedUnary F ((west p q r u).right j.chamber.closedExpression).uno ≫
      (identify F p r).hom =
      Skein.SpatialAlgebra.phasedUnary F ((stackUnaryExpression p q r (exit u)).left
          j.action.closedExpression).uno := by
  apply triangle
  · rw [BinaryExpression.right_e, BinaryExpression.left_e]
    exact west_l ..
  · intro x
    rw [BinaryExpression.right_obj, BinaryExpression.left_obj, west_chain,
        j.chamber.wire_eq, j.action.wire_eq, j.mirror]

lemma identify_right (i : ClosedExpression (intervalColor q r)) (p : SurfacePoints .bare Y)
    (u : SideAttachment false) :
    Skein.SpatialAlgebra.phasedUnary F ((west p q r u).left i).uno ≫ (identify F p r).hom =
      (identify F p q).hom ≫ Skein.SpatialAlgebra.phasedUnary F
        ((stackUnaryExpression p q r (exit u)).right i).uno := by
  apply square
  · rw [BinaryExpression.left_e, BinaryExpression.right_e]
    exact west_r ..
  · intro x
    rw [BinaryExpression.left_obj, BinaryExpression.right_obj]
    exact west_chain ..

end PairedLabel
end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

/-! ## Paired cohomology -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}
open Skein.SpatialAlgebra

open OAI.CategoryTheory.DG.BarGluing
variable {F : GlobalDiagram .bare}

variable (S : ComparisonSpan F E)

abbrev raw (F : GlobalDiagram .bare) (i : BoundaryColor .bare) :=
  (phasedFiber F i.site).toCategory

abbrev label (E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat)
    (i : BoundaryColor .bare) :=
  E.obj ctx⟦i⟧

variable {i j : BoundaryColor .bare}

def ComparesClass (x y : MarkedObject E i) (u : BundledDGHom (raw F i))
    (v : BundledDGHom (CapPairing.label E i)) :
    Prop :=
  ∃ a, u = BundledDGHom.put a ∧ v = BundledDGHom.put (S.transferHomology x y a)

namespace ComparesClass

lemma coeff (x y : MarkedObject E i) (a) :
    ComparesClass S x y (BundledDGHom.put a) (BundledDGHom.put (S.transferHomology x y a)) :=
  ⟨a, rfl, rfl⟩

lemma lift {x y : MarkedObject E i} {v : BundledDGHom (CapPairing.label E i)}
    (l : v.src = x.label) (r : v.dst = y.label) : ∃ u, ComparesClass S x y u v := by
  obtain ⟨a, h⟩ := (S.transferHomology_bij x y).2 (v.atEnds l r)
  exact ⟨_, a, rfl, by rw [h, v.put_atEnds]⟩

variable {S}
variable {x y z : MarkedObject E i} {u u' : BundledDGHom (raw F i)}
  {v v' : BundledDGHom (CapPairing.label E i)}

lemma ends (h : ComparesClass S x y u v) :
    u.src = x.wire ∧ u.dst = y.wire ∧ v.src = x.label ∧ v.dst = y.label := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma comp (h : ComparesClass S x y u v) (k : ComparesClass S y z u' v') :
    ComparesClass S x z (u.compTotal u') (v.compTotal v') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := k
  rw [BundledDGHom.put_compTotal, BundledDGHom.put_compTotal, ← S.transferHomology_mul]
  exact coeff ..

lemma map (h : ComparesClass S x y u v) (f : UnaryExpression i j) :
    ComparesClass S (x.one f) (y.one f)
        (u.map (Skein.SpatialAlgebra.phasedUnary F f.uno)) (v.map (E.map f.erased)) := by
  obtain ⟨a, rfl, rfl⟩ := h
  rw [BundledDGHom.map_arrow]
  refine ⟨_, rfl, ?_⟩
  exact congrArg BundledDGHom.put (S.transferHomology_unaryExpression f
    (fieldGraph (Skein.SpatialAlgebra.phasedUnary F f.uno)) rfl x y a).symm

end ComparesClass

lemma compatibleEndsL {k} (f : BinaryExpression i j k) (x : MarkedObject E i)
    (y : MarkedObject E j) :
    y.one (f.left x.closedExpression) = x.two f y :=
  MarkedObject.ext (BinaryExpression.left_act ..)

lemma compatibleEndsR {k} (f : BinaryExpression i j k) (x : MarkedObject E i)
    (y : MarkedObject E j) :
    x.one (f.right y.closedExpression) = x.two f y :=
  MarkedObject.ext (BinaryExpression.right_act ..)

def RespectsIdentification (x y : PairedLabel E p q)
    (u : BundledDGHom (CapPairing.label E (chamber p q)))
    (v : BundledDGHom (CapPairing.label E (intervalColor p q))) : Prop :=
  ∃ w, ComparesClass S x.chamber y.chamber w u ∧ ComparesClass S x.action y.action
    (w.map (identify F p q).hom) v

namespace RespectsIdentification

variable {S}

lemma ends {x y : PairedLabel E p q} {u v}
    (h : RespectsIdentification S x y u v) :
    u.src = x.chamber.label ∧ u.dst = y.chamber.label ∧ v.src = x.action.label ∧ v.dst =
      y.action.label := by
  obtain ⟨_, hw, ha⟩ := h
  exact ⟨hw.ends.2.2.1, hw.ends.2.2.2, ha.ends.2.2⟩

lemma comp {x y z : PairedLabel E p q} {u u' v v'}
    (h : RespectsIdentification S x y u v) (k : RespectsIdentification S y z u' v') :
    RespectsIdentification S x z (u.compTotal u') (v.compTotal v') := by
  obtain ⟨w, hw, ha⟩ := h
  obtain ⟨w', hw', ha'⟩ := k
  refine ⟨_, hw.comp hw', ?_⟩
  rw [BundledDGHom.map_compTotal (hw.ends.2.1.trans hw'.ends.1.symm)]
  exact ha.comp ha'

lemma left (u : SideAttachment true) (i : MarkedObject E (intervalColor p q))
    {x y : PairedLabel E q r} {w v}
    (h : RespectsIdentification S x y w v) :
    RespectsIdentification S (x.left i u) (y.left i u)
      (w.map (E.map ((east p q r u).left i.closedExpression).erased))
      (v.map (E.map ((stackUnaryExpression p q r (entry u)).left i.closedExpression).erased)) := by
  obtain ⟨z, hw, ha⟩ := h
  have rw' := hw.map ((east p q r u).left i.closedExpression)
  rw [compatibleEndsL, compatibleEndsL] at rw'
  refine ⟨_, rw', ?_⟩
  rw [← BundledDGHom.map_comp, PairedLabel.identify_left, BundledDGHom.map_comp]
  have ra := ha.map ((stackUnaryExpression p q r (entry u)).left i.closedExpression)
  rw [compatibleEndsL, compatibleEndsL] at ra
  exact ra

lemma right (u : SideAttachment false) (i : MarkedObject E (intervalColor q r))
    {x y : PairedLabel E p q} {w v}
    (h : RespectsIdentification S x y w v) :
    RespectsIdentification S (x.right i u) (y.right i u)
      (w.map (E.map ((west p q r u).left i.closedExpression).erased))
      (v.map (E.map ((stackUnaryExpression p q r (exit u)).right i.closedExpression).erased)) := by
  obtain ⟨z, hw, ha⟩ := h
  have rw' := hw.map ((west p q r u).left i.closedExpression)
  rw [compatibleEndsL, compatibleEndsL] at rw'
  refine ⟨_, rw', ?_⟩
  rw [← BundledDGHom.map_comp, PairedLabel.identify_right, BundledDGHom.map_comp]
  have ra := ha.map ((stackUnaryExpression p q r (exit u)).right i.closedExpression)
  rw [compatibleEndsR, compatibleEndsR] at ra
  exact ra

variable (S)

lemma left_action (u : SideAttachment true) (j : PairedLabel E q r)
    {i i' : MarkedObject E (intervalColor p q)}
    {v : BundledDGHom (CapPairing.label E (intervalColor p q))}
    (hv : v.src = i.label) (hv' : v.dst = i'.label) :
    RespectsIdentification S (j.left i u) (j.left i' u)
      (v.map (E.map ((east p q r u).right j.chamber.closedExpression).erased))
      (v.map (E.map ((stackUnaryExpression p q r (entry u)).right
              j.action.closedExpression).erased)) := by
  obtain ⟨z, h⟩ := ComparesClass.lift S hv hv'
  have hw := h.map ((east p q r u).right j.chamber.closedExpression)
  rw [compatibleEndsR, compatibleEndsR] at hw
  refine ⟨_, hw, ?_⟩
  rw [← BundledDGHom.map_comp, PairedLabel.east_comp_identify]
  have ha := h.map ((stackUnaryExpression p q r (entry u)).right j.action.closedExpression)
  rw [compatibleEndsR, compatibleEndsR] at ha
  exact ha

end RespectsIdentification

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

/-! ## Seam-crossing hit -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

variable {F : GlobalDiagram .bare} (S : ComparisonSpan F E)

private lemma map_id {z : TermContext (BoundaryColor .bare)} (f : z ⟶ z)
    (h : f = 𝟙 z) (hf : Active f) : E.map hf = 𝟙 _ := by
  subst f; exact E.map_id _

variable (E p q) in
lemma stackLeft_identityObject (P : VerticalStack.Pair) :
    E.map ((stackUnaryExpression p p q P).left (MarkedObject.identityObject E
          p).closedExpression).erased = 𝟙 _ := by
  apply map_id
  refine ((incidenceDiagramMarkingAssignment .bare Y).map_left (p := p) (q := p)
      (@Seam.NullaryArrow.unit (incidenceDiagram .bare Y) p) q
    (x := (MarkedObject.identityObject E p).closedExpression) (by rfl) P).symm.trans (Eq.trans ?_
      ((incidenceDiagramMarkingAssignment .bare Y).intervalColorRename.functor.map_id
      (ctx⟦VerticalStack.cell (s := incidenceDiagram .bare Y) p q⟧)))
  apply congrArg
  refine WordGrammar.hom_ext ?_
  intro i; obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  funext _
  rfl

variable (E p q) in
lemma stackRight_identityObject (P : VerticalStack.Pair) :
    E.map ((stackUnaryExpression p q q P).right (MarkedObject.identityObject E
          q).closedExpression).erased = 𝟙 _ := by
  apply map_id
  let A := incidenceDiagramMarkingAssignment .bare Y
  refine (A.map_right (p := q) (q := q) (@Seam.NullaryArrow.unit (incidenceDiagram .bare Y) q) p
    (x := (MarkedObject.identityObject E q).closedExpression) (by rfl) P).symm.trans (Eq.trans ?_
    (A.intervalColorRename.functor.map_id (ctx⟦VerticalStack.cell (s := incidenceDiagram .bare Y) p q⟧)))
  apply congrArg
  refine WordGrammar.hom_ext ?_
  intro i; obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  funext _
  rfl

lemma left_mark (a : MarkedObject E (intervalColor p q)) (r : SurfacePoints .bare Y)
    (P : VerticalStack.Pair) :
    E.map ((stackUnaryExpression p q r P).left a.closedExpression).erased =
      (markedAction E Y).left a.mark r :=
  ((incidenceDiagramMarkingAssignment .bare Y).left E a.mark r (x := a.closedExpression) rfl P).symm

lemma right_mark (a : MarkedObject E (intervalColor p q)) (r : SurfacePoints .bare Y)
    (P : VerticalStack.Pair) :
    E.map ((stackUnaryExpression r p q P).right a.closedExpression).erased =
      (markedAction E Y).right a.mark r :=
  ((incidenceDiagramMarkingAssignment .bare Y).right E a.mark r (x := a.closedExpression) rfl
      P).symm

variable (E) in
structure CapData (p q : SurfacePoints .bare Y) where
  d : Skein.SeamNormalization.Depth
  x : PairedLabel E p p
  y : PairedLabel E q q
  x_action_eq_identity : x.action = MarkedObject.identityObject E p
  y_action_eq_identity : y.action = MarkedObject.identityObject E q

namespace CapData
variable (s : CapData E p q)

def eastStep := s.d.quarter.step true

def westStep := s.d.step false

def start := s.x.shifted s.d

lemma start_action_eq_identity : s.start.action = MarkedObject.identityObject E p :=
  s.x.shifted_action_eq_identity s.d s.x_action_eq_identity

variable (a : MarkedObject E (intervalColor p q))

def westChamberExpression := (west p p q s.westStep).right s.start.chamber.closedExpression

def westActionExpression := (stackUnaryExpression p p q (exit s.westStep)).left s.start.action.closedExpression

def eastChamberExpression := (east p q q s.eastStep).right s.y.chamber.closedExpression

def eastActionExpression := (stackUnaryExpression p q q (entry s.eastStep)).right s.y.action.closedExpression

lemma map_westActionExpression : E.map s.westActionExpression.erased = 𝟙 _ := by
  rw [westActionExpression, start_action_eq_identity, stackLeft_identityObject]

lemma map_eastActionExpression : E.map s.eastActionExpression.erased = 𝟙 _ := by
  rw [eastActionExpression, s.y_action_eq_identity, stackRight_identityObject]

def attachWest := s.start.right a s.westStep

def attachEast := s.y.left a s.eastStep

lemma attachWest_chamber : a.one s.westChamberExpression = (s.attachWest a).chamber := compatibleEndsR ..

lemma attachWest_action : a.one s.westActionExpression = (s.attachWest a).action := compatibleEndsL ..

lemma attachEast_chamber : a.one s.eastChamberExpression = (s.attachEast a).chamber := compatibleEndsR ..

lemma attachEast_action : a.one s.eastActionExpression = (s.attachEast a).action := compatibleEndsR ..

def composeCoefficients (f : BundledDGHom (CapPairing.label E (chamber p p)))
    (g : BundledDGHom (CapPairing.label E (chamber q q))) :=
  (f.map (E.map ((west p p q s.westStep).left a.closedExpression).erased)).compTotal
    (g.map (E.map ((east p q q s.eastStep).left a.closedExpression).erased))

variable {a} {b : MarkedObject E (intervalColor q p)}
variable (j : (markedAction E Y).Adj a.mark b.mark)

def transportCap :=
  (BundledDGHom.put j.η).map (E.map (Skein.SeamNormalization.CylinderAction.offsetMap
        (meridianSplit Y) s.d s.x.chamber).erased)

lemma lift :
    RespectsIdentification S s.start (s.x.below s.d a b) (s.transportCap j)
      (BundledDGHom.put j.η) := by
  have h := RespectsIdentification.left_action S s.d.offsetInsertion s.x
    (i := MarkedObject.identityObject E p) (i' := a.join b Skein.SeamNormalization.offsetPair) (v := BundledDGHom.put j.η)
    (MarkedObject.identityObject_pin E p) (a.composite_eq_join_label b _)
  rw [PairedLabel.left_join_eq_below, s.x_action_eq_identity, stackRight_identityObject, BundledDGHom.map_id] at h
  exact h

lemma triangle {g} (hg : RespectsIdentification S (s.x.above s.d a b) s.y g
      (BundledDGHom.put j.ε)) :
    RespectsIdentification S (s.attachWest a) (s.attachEast a) (s.composeCoefficients a
        (s.transportCap j) g)
      (BundledDGHom.one _ a.label) := by
  have hf := RespectsIdentification.right s.westStep a (s.lift S j)
  have h := RespectsIdentification.left s.eastStep a hg
  have m : (s.x.above s.d a b).left a s.eastStep = (s.x.below s.d a b).right a s.westStep :=
    PairedLabel.left_right ..
  rw [m] at h
  have k := hf.comp h
  rw [left_mark, right_mark, ((BundledDGHom.compMapsToId_iff ..).mp j.leftTriangle).2, a.pin] at k
  exact k

end CapData
end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere
