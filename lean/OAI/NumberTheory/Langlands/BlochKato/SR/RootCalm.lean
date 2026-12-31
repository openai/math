module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Root
import OAI.NumberTheory.Langlands.BlochKato.SR.GentleSlope
import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Leased.StillRig
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Calm at center
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

lemma mass_positive (n m : ℕ) : 0 < mass n m := by unfold mass; positivity

def Venue.headroom (A : Venue T) := Real.sqrt (mass n m) + 2*A.s.force

theorem Venue.headroom_pos (A : Venue T) : 0 < A.headroom :=
  add_pos (Real.sqrt_pos_of_pos (mass_positive ..)) (mul_pos (by norm_num) A.s.force_pos)

theorem Screen.Running.speed_lon (h : T.Running) (x y : T.DeskState i (T.Y i)) :
    lon x - lon y ≤ Real.sqrt (mass n m)*dist x y := by
  rw [← h.rate_house i, mul_comm]
  exact le_of_abs_le (abs_lon_sub_le ..)


namespace Root
variable {A : Venue T} (r : Root A)

theorem slope (o) {x} (hx : x ∈ ((T.pot i).side o).dom) :
    (T.pot i).side o x - r.level o i ≤ A.headroom * dist x (r.y i) + T.dust i := by
  refine gentle_slope (r.booked.leased.pot_reserve i) (r.mem i) A.headroom_pos ?_ o x hx
  intro y hy
  have z := r.good.toRunning.speed_lon y (r.y i)
  have b o : A.nectar i o (r.y i) radii - A.nectar i o y radii ≤ A.s.force * dist y (r.y i) := by
    rw [dist_comm]; exact le_of_abs_le (r.good.hum_speed ..)
  have p := r.upper i y hy
  simp only [Venue.pressure,Fintype.sum_bool] at p
  unfold Venue.headroom
  linear_combination p + z + b false + b true

end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
