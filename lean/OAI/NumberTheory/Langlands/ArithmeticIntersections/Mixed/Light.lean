module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DaylightAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Daylight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot
import OAI.NumberTheory.Langlands.MarkingBasic

/-!
# Daylight at rate one

Wrapper of `Finish.daylightAPI`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem light [HaveSun] (B : Base) [B.Valid] (T : PlaceTower) :
    ∃ (s : Spindle B.R) (d : Flow B s) (N : Sky finiteKit B.R)
      (G : GLift N) (M : Sky.Screen B N (Meters.Physical.script T)),
      s.Valid B.pal Set.univ 1 ∧ d.Good T ∧ G.Good ∧
      M.Valid Set.univ Meters.Physical.rate 1 ∧
      Marking.Joint (d.marking T ⊔ M.mark G Meters.Physical.stencil) := by
  let := Finish.daylightAPI
  obtain ⟨s, d, P, hs, hd, hp, hj⟩ := daylight B T
  exact ⟨s, d, P.skyAt 1, P.liftAt 1, P.screenAt 1,
    hs, hd, hp.liftAt 1, hp.screenAt 1, hj.mono (sup_le_sup le_rfl (P.markAt_le 1))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
