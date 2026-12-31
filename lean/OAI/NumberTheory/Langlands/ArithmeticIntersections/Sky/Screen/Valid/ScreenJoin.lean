module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-! # Coherence of measurements under joining rates -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid

open EN Meters

variable {K : LabelKit} {B : Base} {N : Sky K B.R} [N.Good]
  {A : RateAtlas K} {S : Script finiteKit} {M : Screen B N (S.multi A)}
  {E r m} (h : M.Valid E r m)
  {a b w : PosReal}
include h

theorem join_sample {p} (hp : p ∈ E) (i : S.samples.Name p) (hw : a + b = w) :
    push (A.join hw _)
      (repeated ((M.slot a).sample i) ⊗ₑ repeated ((M.slot b).sample i)) =
    repeated ((M.slot w).sample i) :=
  (h.good_prime hp).join_sample i hw

theorem join_shot (he : E.Nonempty) (i : S.shots.Name) (hw : a + b = w) :
    push (A.join hw _)
      (repeated ((M.slot a).shot i) ⊗ₑ repeated ((M.slot b).shot i)) =
    repeated ((M.slot w).shot i) := by
  obtain ⟨p,hp⟩ := he
  apply N.detect (B.prime p)
  intro t ht
  rw [← push_dilate, dilate_tens, Solar.map_push, Solar.map_tens]
  exact (h.good_prime hp).join_shot i ⟨t,ht.le⟩ hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
