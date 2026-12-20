module

public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Metric.AuxTurn
public import OAI.NumberTheory.BSD.AG.End.Turn

/-!
## Compatibility of the two rotations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC

variable [PtAPI] [CoordAPI] [TurnAPI]

lemma ofPt_turnPt (P : Pt) :
    ofPt auxCurve (turnPt P) = turn (.of ℂ) Complex.I (ofPt auxCurve P) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨z,x,y⟩ := coords_ofPt auxCurve hp
  obtain ⟨z',x',y'⟩ := coords_ofPt auxCurve ((turnPt_eq_zero P).not.mpr hp)
  obtain ⟨z'',x'',y''⟩ :=
    (isTurn Complex.I_sq (ofPt auxCurve P)).unit (by rw [z]; exact isUnit_one)
  exact Curve.ext (by rw [z',z'',z]) (by rw [x',x'',x,x_turnPt]) (by rw [y',y'',y,y_turnPt])

lemma toPt_turn (P : Curve auxCurve (.of ℂ)) :
    toPt auxCurve (turn (.of ℂ) Complex.I P) = turnPt (toPt auxCurve P) := by
  obtain ⟨P, rfl⟩ := (ofPt_bijective auxCurve).2 P
  rw [← ofPt_turnPt, toPt_ofPt, toPt_ofPt]

end OAI.NumberTheory.BSD.AG.Curve
