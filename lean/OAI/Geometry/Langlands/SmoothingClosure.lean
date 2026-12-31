module

public import OAI.NumberTheory.Langlands.BTSmoothing
import OAI.Geometry.Langlands.SmoothCAT
import OAI.NumberTheory.Langlands.BTMetric
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.Probability.Langlands.Call

/-!
# Smoothing: closure
-/

noncomputable section
namespace OAI.Geometry.Langlands

open NumberTheory.Langlands Probability.Langlands
open BT _root_.MeasureTheory Set _root_.Filter
open scoped Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X]
variable (o : X) (w : PosReal) (x y : X)

open SmoothCAT (base rad_sq law)

private theorem through (h : d₂ x y = d₂ x o + d₂ o y) :
    dist (smth o w x) (smth o w y) = d₂ x y := by
  let := BT.metricSpace X
  have := BT.cat X
  simp only [← dist_eq_d₂] at *
  rcases eq_or_ne x y with rfl | hn
  · simp
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hn
  let t := dist x o / d
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by unfold d; linarith [dist_nonneg (x := o) (y := y)])
  have he : t * d = dist x o := div_mul_cancel₀ _ hd.ne'
  have ha : interp x y t = o := by
    apply (dist_eq_zero.mp (dist_interp_eq_zero ht ht' ?_ ?_)).symm
    · rw [dist_comm]
      exact he.ge
    · rw [sub_mul, one_mul]
      change _ ≤ _ - t * d
      rw [he]; linarith
  rw [interp_eq_apt] at ha
  simpa only [apt_zero, apt_id, ← dist_eq_d₂] using (law o).dist_apt w x y 0 .id _ ha

private theorem law_end {r} (h : IsBTRay o r) :
    (rayFlag o w r).law = displacement o (r 1) := by
  exact measure_ext_of_callPayoff (rayFlag o w r).l2.l1
    ((memLp_displacement o _).integrable (by norm_num))
    (fun t => ((law o).ray_call w h t).trans (callPayoff_displacement o _ t).symm)


public theorem smoothingAPI : SmoothingAPI where
  ge_smth o w x := (base o w x).1
  law_smth o w x := (base o w x).2
  radius_sq := rad_sq
  contraction o := (law o).contraction
  through_origin := through
  tendsto_dist o := (law o).tendsto_dist
  smth_ray w _ h := ((law _).ray_limit w h).2
  law_rayFlag w _ h := law_end _ w h
  layer_rayFlag hw _ hr := (law _).layer hw hr

end OAI.Geometry.Langlands

