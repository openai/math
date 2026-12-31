module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.LMS.Rail
import OAI.NumberTheory.Langlands.LMS.Rail.RailGeo
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.EN.PredictionClosure
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Paper 1: auxiliary claims for fixed-markers

Core result `fixed:prediction`: `PredictionClosure`.
Here: `fixed:tag` calculation, and applicability
using just generic anchors in a metric system.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open FinLaw (unif)

variable {A B C : Lab finiteKit}

/-- The `fixed:tag` bound at rate `w`, also for an arbitrary predictor. -/
theorem dist_scaled_tag_sq_le
    {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
    (p : Piece A B) (q : Piece A C) (he : Nat.card B = Nat.card C)
    [AddCommGroup C] (f : B → C) {m : ℝ} (hm : 0 < m) :
    dist (dilate (√m)⁻¹ (tag G p)) (dilate (√m)⁻¹ (tag G q)) ^ 2 ≤
      w * (4 * (unif A).entropy (fun x => q x - f (p x)) / m) := by
  have := predictionResults.predict_tag h p q f
  rw [dist_dilate _ _ (by positivity), mul_pow, inv_pow, Real.sq_sqrt hm.le,
    ← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff_of_pos_right hm]
  rw [dist_sq_eq, h.dist_tag_zero_sq, h.dist_tag_zero_sq, he]
  linarith

/-- Application bridge to any system of generic anchors.
The anchors embed into a copy (in the metric system) of an
entropy geometry; hence can read off the inequalities of
`predictionResults` (for the tags built directly from the anchors,
by the formula below). -/
theorem prediction_setup
    {D : Ac.{0}} [Tensor D] [Rows D]
    {S : LMS D} [S.Cone] {F : SGFun finiteKit.groupoid (Row.core D)}
    {c : ∀ A : Lab finiteKit, ℝ → S (F.row A)} (h : S.Rail F c)
    {w : ℝ} (hw : ∀ A, dist (c A 1) 0 ^ 2 = w * Real.log (Nat.card A)) :
    ∃ G : Geo finiteKit, IsCone G ∧ HasRate G w ∧
      ∃ P : Print G S F 1,
        P.line = c ∧
        ∀ {A B} (p : Piece A B), P (tag G p) =
          S.act (F.iso p.coord.symm)
            (S.act (F.mulIso B p.rest) (S.mul (c B 1) 0)) := by
  have := LMS.centerAPI.{0}
  refine ⟨h.geo, inferInstance, fun A => (h.rate A).trans (hw A), h.stamp,
    funext h.line_stamp, ?_⟩
  intro A B p
  rw [tag_def, Print.map_push, Print.map_tens, Print.map_zero, h.stamp_anchor]

end OAI.NumberTheory.Langlands.EN
