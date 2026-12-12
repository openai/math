import OAI.Geometry.Skein.WeightedTangle.OppositeLabels
import OAI.Geometry.Skein.WeightedTangle.PortOrientation
import OAI.Geometry.Skein.WeightedTangle.Realization.SiteMaps

/-!
Forgetting weights, reversal and reweighting give transformations of site families and their labeled
operations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Realization
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

namespace SiteTransformation

def forgetWeights : SiteTransformation where
  chamber M := M
  site := Site.forgetWeights
  site_plot := SitePlot.forgetWeights
  placement f := f
  refl _ := rfl
  comp _ _ := rfl
  regularOp := RegularOp.forgetWeights
  var := RegularOp.forgetWeights_var
  graft A := A.forgetWeights_graft
  plot := RegularOpPlot.forgetWeights
  finiteTransport A _ c n := by
    rw [A.forgetWeights_weightZero c n, support_zero]
    exact finite_empty

def minus : SiteTransformation where
  chamber := Manifold.Collars.CollaredPiece.neg
  site := Site.minus
  site_plot := SitePlot.minus
  placement := Manifold.Collars.OrientedEmbedding.neg
  refl _ := rfl
  comp _ _ := rfl
  regularOp := RegularOp.minus
  var := RegularOp.minus_var
  graft A := A.minus_graft
  plot := RegularOpPlot.minus
  finiteTransport _ p := p

def reweighting (r : Reweighting) : SiteTransformation where
  chamber M := M
  site := r.site
  site_plot := r.site_plot
  placement f := f
  refl _ := rfl
  comp _ _ := rfl
  regularOp := r.regularOp
  var := r.regularOp_var
  graft A := r.regularOp_graft A
  plot := r.regularOp_plot
  finiteTransport := FiniteNonzeroFibers.reweighting r

private lemma operation_heq
    {x y : I → SpatialAlgebra.Color (SpatialAlgebra.allSignatures .bare) P} {s t}
    (a : SpatialAlgebra.Operation x s) (b : SpatialAlgebra.Operation y t) (same : ∀ i, x i = y i)
      (endp : s = t)
    (u : a.used = b.used) (v : ∀ p, HEq (a.op p) (b.op p)) :
    HEq a b := by
  cases funext same; cases endp
  exact heq_of_eq (PartialOp.bareOperation_ext a b u v)

lemma project_fixed (g : SiteTransformation)
    (c : ∀ {P : Topology.Prism} (x : SiteFamily P), (g.siteFamily x).asPlot.showColor =
        x.asPlot.showColor)
    (p : ∀ {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I →
          Manifold.Collars.CollaredPiece 2}
      {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp t s),
      HEq (g.regularOp A).pack A.pack) :
    g.move ⋙ Realization.project.totalMap = Realization.project.totalMap := by
  unfold move
  rw [← IndexedSubstitution.Map.totalMap_comp]
  refine IndexedSubstitution.Map.totalMap_eq_of_term (fun _ => c) ?_
  intro _ x s A
  have e :=
    operation_heq (g.movingOp A).operationFamily A.operationFamily (fun i => c (x.color i)) (c s) rfl
    (fun i => p (PartialOp.admissibleOp A i))
  exact e

lemma project_negative (g : SiteTransformation)
    (c : ∀ {P : Topology.Prism} (x : SiteFamily P),
      (g.siteFamily x).asPlot.showColor = x.asPlot.showColor.minus)
    (p : ∀ {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I →
          Manifold.Collars.CollaredPiece 2}
      {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp t s),
      HEq (g.regularOp A).pack A.pack.opposite) :
    g.move ⋙ Realization.project.totalMap = Realization.project.totalMap ⋙
      SpatialAlgebra.minus .bare := by
  unfold SpatialAlgebra.minus move
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  refine IndexedSubstitution.Map.totalMap_eq_of_term (fun _ => c) ?_
  intro _ x s A
  have e :=
    operation_heq (g.movingOp A).operationFamily A.operationFamily.minus (fun i => c (x.color i)) (c s) rfl
    (fun i => p (PartialOp.admissibleOp A i))
  exact e

lemma forgetWeights_project :
    forgetWeights.move ⋙ Realization.project.totalMap = Realization.project.totalMap := by
  apply project_fixed forgetWeights (fun _ => rfl)
  intro _ _ _ _ _ _ A
  have e := heq_of_eq A.pack_forgetWeights
  exact e

lemma minus_project :
    minus.move ⋙ Realization.project.totalMap = Realization.project.totalMap ⋙
      SpatialAlgebra.minus .bare := by
  apply project_negative minus (fun _ => rfl)
  intro _ _ _ _ _ _ A
  have e := heq_of_eq A.minus_pack
  exact e

lemma reweighting_project (r : Reweighting) :
    (reweighting r).move ⋙ Realization.project.totalMap = Realization.project.totalMap := by
  apply project_fixed (reweighting r) (fun _ => rfl)
  intro _ _ _ _ _ _ A
  have e := heq_of_eq (r.pack A)
  exact e

lemma forgetWeights_forgetWeights :
    forgetWeights.compose forgetWeights = forgetWeights := by
  refine SiteTransformation.ext _ _ rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) ?_
  intro _ _ _ _ _ _ A
  have e : HEq A.forgetWeights.forgetWeights A.forgetWeights :=
    heq_of_eq (RegularOp.by_pack A.forgetWeights.forgetWeights_weightZero A.forgetWeights_weightZero A.forgetWeights.pack_forgetWeights)
  exact e

lemma reweighting_forgetWeights (r : Reweighting) :
    (reweighting r).compose forgetWeights = forgetWeights := by
  refine SiteTransformation.ext _ _ rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) ?_
  intro _ _ _ _ _ _ A
  have e : HEq (r.regularOp A).forgetWeights A.forgetWeights :=
    heq_of_eq (RegularOp.by_pack (r.regularOp A).forgetWeights_weightZero A.forgetWeights_weightZero
      ((r.regularOp A).pack_forgetWeights.trans ((r.pack A).trans A.pack_forgetWeights.symm)))
  exact e

lemma forgetWeights_minus_forgetWeights :
    forgetWeights.compose (minus.compose forgetWeights) = minus.compose forgetWeights := by
  refine SiteTransformation.ext _ _ rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) ?_
  intro _ _ _ _ _ _ A
  have e : HEq A.forgetWeights.minus.forgetWeights A.minus.forgetWeights :=
    heq_of_eq (RegularOp.by_pack A.forgetWeights.minus.forgetWeights_weightZero A.minus.forgetWeights_weightZero
      (A.forgetWeights.minus.pack_forgetWeights.trans ((A.forgetWeights.minus_pack.trans
        (congrArg Insertion.opposite A.pack_forgetWeights)).trans (A.minus.pack_forgetWeights.trans A.minus_pack).symm)))
  exact e

end SiteTransformation

end Realization
open Realization

variable {X Y : Labels}

def LabelMap.labelAction (f : LabelMap X Y) : LabelAction SiteTransformation.id X Y where
  label := f.send
  closedTerm := f.apply
  term := f.apply
  atom := f.atom
  pure A := f.ofAdmissibleOp A.toAdmissibleOp _
  slot _ _ := rfl
  plug := f.plug
  plot := f.plot
  plot_term := f.plot
  hasFiniteFibers a := a
  hasFiniteFibers_term a := a

def ForgetfulLabels.labelAction (f : ForgetfulLabels X Y) :
    LabelAction SiteTransformation.forgetWeights X Y where
  label := f.labelAtSite _
  closedTerm := f.closedTerm
  term := f.term
  atom := f.atom
  pure := f.pure
  slot _ _ := rfl
  plug := f.plug
  plot := f.termMap.plot
  plot_term := f.plot_term
  hasFiniteFibers := (f.holdsHasFiniteFibers True True).preservesFiniteness
  hasFiniteFibers_term := (f.holdsHasFiniteFibers True True).term

def OppositeLabels.labelAction (f : OppositeLabels X Y) :
    LabelAction SiteTransformation.minus X Y where
  label := f.send
  closedTerm := f.closedTerm
  term := f.term
  atom := f.atom
  pure A := f.ofAdmissibleOp A.toAdmissibleOp _
  slot _ _ := rfl
  plug := f.plug
  plot := f.plot_closedTerm
  plot_term := f.plot_term
  hasFiniteFibers a := a
  hasFiniteFibers_term a := a

def Reweighting.LabelAction.labelAction {r : Reweighting} (f : Reweighting.LabelAction r X Y) :
    Realization.LabelAction (.reweighting r) X Y where
  label := (f.functorialAction True).labelAtSite _
  closedTerm := f.closedTerm
  term := f.term
  atom := (f.functorialAction True).atom
  pure := f.pure
  slot _ _ := rfl
  plug := f.plug
  plot := (f.termMap True).plot
  plot_term := (f.functorialAction True).plot_term
  hasFiniteFibers := (f.holdsHasFiniteFibers True).preservesFiniteness
  hasFiniteFibers_term := (f.holdsHasFiniteFibers True).term

end

end OAI.Geometry.Skein.WeightedTangle
