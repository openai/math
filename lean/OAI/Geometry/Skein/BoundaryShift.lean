import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Tangle.BoundaryCharge

/-!
The signed-point data on the reversed boundary determine the grading shift of the double.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle CylinderMovie

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

lemma TangleCategory.charge_neg (p : Configuration Y) :
    charge (Y := Y.neg) p = -charge (Y := Y) p := by
  rw [charge, charge, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun x hx => Tangle.OrientedCut.boundarySign_neg (Y := Y) p hx)

lemma EnhancedSewing.charge_eq (p : SurfacePoints h Y) :
    charge (Y := Y) p.points = 2 * positiveCount (Y := Y) p - phasedPoints p := by
  rw [charge, positiveCount, phasedPoints]
  rw [← Finset.sum_boole, Finset.mul_sum,
    show (p.points.sites.card : ℤ) = ∑ _ ∈ p.points.sites, (1:ℤ) from by simp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by split <;> norm_num)

variable {b : OpenManifold 2} {M : Manifold.Collars.OrientedBody b} {p : PhasedPoints h b}

lemma EnhancedSewing.doubleModule_boundaryShift (x : EnhancedSewing.PhasedTangle (endAt M p)) :
    2 * EnhancedSewing.boundaryShift M p = phasedPoints p := by
  let Y := Manifold.Collars.CollaredPiece.orientedBoundary ⟨_, M⟩
  rw [← sub_eq_zero]
  exact (charge_eq (Y := Y.neg) p).symm.trans
    ((charge_neg (Y := Y) p.points).trans (by rw [x.tangle.boundary_zero, neg_zero]))

lemma PrismEvaluation.degreeShift_eq_boundaryShift (x : EnhancedSewing.PhasedTangle (endAt M p)) :
    CylinderMovie.boundaryShift (site (endAt M p)) = (0, EnhancedSewing.boundaryShift M p) := by
  change (0, ((TangleCategory.support p.points.w).ncard : ℤ) / 2) = _
  rw [spot_support, ncard_coe_finset, ← phasedPoints, ← doubleModule_boundaryShift x]
  simp

end

end OAI.Geometry.Skein
