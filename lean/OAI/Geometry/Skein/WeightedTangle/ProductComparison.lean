import OAI.Geometry.Skein.WeightedTangle.Crossing.StackingStrands
import OAI.Geometry.Skein.WeightedTangle.DiskEquivalence

/-!
Moving the two input intervals gives isomorphic binary products in the weighted tangle
category. The disk equivalence identifies these products with stacking.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing SignedDisk TangleCategory PhasedTangle Skein
open Crossing CylinderReparam

variable {M : Manifold.Collars.CollaredPiece 2} {A : OrdinaryTheory} {P : Topology.Prism}

namespace OrdinaryTheory
variable {K : Bool → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (K i)}

lemma iso_term {x : P → ClosedTerm A.labels True s} (h : TermPlot x) (p q : P) :
    (A.interpretation.category s).Isomorphic (A.interpretation.eval (x p))
      (A.interpretation.eval (x q)) := by
  let z := TermPath.reg (g := True) p q h
  exact ⟨⟨A.transport.transportArrow z, A.transport.transportArrow_grade z,
        A.transport.transportArrow z.symm, A.transport.transportArrow_grade z.symm,
        A.transport.transportArrow_inverts z⟩⟩

abbrev binaryOp (A : OrdinaryTheory) (R : Term A.labels True t s) :
    Morita.BundledCategory.Bifunctor (A.interpretation.category (t false))
      (A.interpretation.category (t true)) (A.interpretation.category s) :=
  (A.binary R).op

lemma iso_binaryOp {R : P → Term A.labels True t s} (h : TermPlot R) (p q : P) (x y) :
    (A.interpretation.category s).Isomorphic ((A.binaryOp (R p)).obj₂ x y)
      ((A.binaryOp (R q)).obj₂ x y) := by
  obtain ⟨_, i⟩ := A.labelSurjective _ x
  obtain ⟨_, j⟩ := A.labelSurjective _ y
  refine ((A.binaryOp _).isomorphic i j).trans (Morita.BundledCategory.Isomorphic.trans ?_
      ((A.binaryOp _).isomorphic i j).symm)
  refine Morita.BundledCategory.Isomorphic.trans ⟨(A.binary _).app _ _⟩
    (Morita.BundledCategory.Isomorphic.trans ?_ ⟨((A.binary _).app _ _).symm⟩)
  exact iso_term (h.plug (fun _ => .const _)) p q

lemma binaryOp_duo {c : TangleCategory.Site} {z : Bool → TangleCategory.Site}
    (f : BinaryPlacement (z false) (z true) c) (cod : Nonempty (DecoratedTangle (unphased c)))
    (dom : ∀ i, Nonempty (DecoratedTangle (unphased (z i))))
    (dom' : ∀ i, Nonempty (DecoratedTangle (unphasedPair (z false) (z true) i)))
    (big : NondegenerateInputs (fun i => (z i).m) c.m)
    (big' : NondegenerateInputs (PairedChambers (z false).m (z true).m) c.m) :
    A.binaryOp (.weightZero A.labels dom cod (Cylinder.binaryAt z f) big) =
    A.binaryOp (.weightZero A.labels dom' cod (ordinaryBinary f) big') := by
  obtain ⟨_, _, rfl⟩ := Cylinder.pairSite_ex z
  rfl

end OrdinaryTheory

open DiskComparison

variable (d : StackingBoundaries)
    (l : ∀ i, Nonempty (DecoratedTangle (unphased (d.source i))))
    (r : Nonempty (DecoratedTangle (unphased d.target)))

lemma nondegenerateInputsMix :
    NondegenerateInputs (fun _ : Bool => Manifold.Collars.planeDisk.cylinder)
      Manifold.Collars.planeDisk.cylinder :=
  fun _ => boundaryDataNondegenerateInputs false

abbrev OrdinaryTheory.mix (A : OrdinaryTheory) (f : CylinderReparam.OrderedPair) :=
  A.binaryOp (.weightZero A.labels l r (d.mix f) nondegenerateInputsMix)

private lemma edge :
    Reparam (FramedFamily.vec ℝ) FramedFamily.R (id : unitInterval → unitInterval) :=
  SmoothChangeOn.reparam (show SmoothChangeOn (FramedFamily.vec ℝ) FramedFamily.R unitInterval
      unitInterval id from
    ⟨Set.mapsTo_id _, fun x _ => (FramedFamily.smoothAt_id (A := FramedFamily.R) (x := x)).smoothGermWithin⟩)

lemma OrdinaryTheory.mix_slide (f g : CylinderReparam.OrderedPair) (x y) :
    (A.interpretation.category (.weightZero _ r)).Isomorphic
      ((A.mix d l r f).obj₂ x y) ((A.mix d l r g).obj₂ x y) := by
  have m : TermPlot (fun t : Topology.Prism.interval =>
      Term.weightZero A.labels (g := True) l r (d.mix (f.slide g t.val)) nondegenerateInputsMix) :=
    .pure _ (.weightZero _ _ _ (((d.slide f g).reparam WeightedTangle.edge).plot)
      (x := fun _ i => (l i).some) (fun _ => .const _))
  have j := OrdinaryTheory.iso_binaryOp m 0 1 x y
  erw [f.slide_zero, f.slide_one] at j
  exact j

namespace DiskEquivalence

variable {K : BallOperations} {T : TangleOperations} {S : SignedDisk.Sector}
    {V : TangleAction K T S}

abbrev stops (w : Fin 3 → OrderedConfig) : StackingBoundaries := fun k => (w k).config

variable (w : Fin 3 → OrderedConfig)
    (l : ∀ i, Nonempty (DecoratedTangle (unphased ((stops w).source i))))
    (r : HasTangle (w 0) (w 2))

lemma half :
    A.mix (stops w) l r .half =
      couple A (l false) (l true) r
        (T.stack (w 0).config (w 1).config (w 2).config) := by
  unfold OrdinaryTheory.mix
  rw [StackingBoundaries.mix_half _ T]
  exact OrdinaryTheory.binaryOp_duo _ r l (pairOk (l false) (l true)) _
    boundaryDataNondegenerateInputs

lemma mix_binaryCompatibility (H : DiskEquivalence V A) (f : CylinderReparam.OrderedPair)
    (x : S.field (w 0) (w 1)) (y : S.field (w 1) (w 2)) :
    (targetCategory A r).Isomorphic ((H.comparison r).obj ((S.stack ..).obj (x, y)))
      ((A.mix (stops w) l r f).obj₂
        ((H.comparison (l false)).obj x) ((H.comparison (l true)).obj y)) := by
  refine Morita.BundledCategory.Isomorphic.trans ?_ (A.mix_slide (stops w) l r .half f _ _)
  rw [half (T := T)]
  exact H.binaryCompatibility (.stack (w 0) (w 1) (w 2)) _ _ r x y

end DiskEquivalence
end WeightedTangle

end

end OAI.Geometry.Skein
