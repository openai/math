module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.GoodCost
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.Tits.TitsCone
import Mathlib.Tactic.LinearCombination

/-!
# Asymptotic isometry of the sun

At positive weight, finite-height directions are sent isometrically
to the Tits cone. Indeed, use references going to infinity along
the Tits cone sum of the images, in cost subadditivity. This forces
that sum to have norm no bigger than the norm of the original cone sum.
-/

namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter Topology

variable {K : LabelKit} {V : Type} {W : World K V} [WorldLaw W] {A : Lab K}
  {x y : State W.gen A} {v : V}

local notation "R" => Solar.atLab (World.sun W v) A

lemma sun_J_bound (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤)
    (z : State (W.loc v) A) :
    W.wt v * ((R).J x z + (R).J y z - (R).J (coneAdd x y) z) ≤
      (W.height x).toReal + (W.height y).toReal := by
  classical
  let u : ∀ v, State (W.loc v) A := Function.update (fun _ => 0) v z
  have hu := (W.good_localCost {v} u).coneAdd_le x y
  simp only [World.localCost, baseCost, Finset.sum_singleton, u, Function.update_self] at hu
  have hn (x : State W.gen A) := WorldLaw.height_nonneg (W := W) x
  have hb (x : State W.gen A) := (lt_of_lt_of_le EReal.bot_lt_zero (hn x)).ne'
  rw [← EReal.coe_toReal hx (hb x), ← EReal.coe_toReal hy (hb y)] at hu
  have := (add_le_add (hn (coneAdd x y)) le_rfl).trans hu
  rw [zero_add, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at this
  linarith

lemma sun_pair_bound (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) (hv : 0 < W.wt v)
    (ξ : Tits (State (W.loc v) A)) :
    pairing ((R).dir x) ξ + pairing ((R).dir y) ξ ≤ dist (coneAdd x y) 0 * dist ξ 0 := by
  let d := pairing ((R).dir x) ξ + pairing ((R).dir y) ξ - dist (coneAdd x y) 0 * dist ξ 0
  let H := (W.height x).toReal + (W.height y).toReal
  suffices W.wt v * d ≤ 0 from sub_nonpos.mp (nonpos_of_mul_nonpos_right this hv)
  refine ge_of_tendsto (tendsto_const_nhds (x := H) |>.div_atTop tendsto_id) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply (le_div_iff₀ ht).mpr
  refine le_trans ?_ (sun_J_bound hx hy (ξ.ray 0 t))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hv.le
  have h₁ := (R).J_ray x 0 ξ ht.le
  have h₂ := (R).J_ray y 0 ξ ht.le
  rw [SunMap.J_zero_right] at h₁ h₂
  have h₃ := (abs_le.mp ((R).abs_J (coneAdd x y) (ξ.ray 0 t))).2
  rw [Tits.dist_ray_base _ _ ht.le] at h₃
  unfold d
  linarith

lemma sun_dir_dist (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) (hv : 0 < W.wt v) :
    dist ((R).dir x) ((R).dir y) = dist x y := by
  refine le_antisymm ((R).dist_dir_le ..) ?_
  let a := (R).dir x
  let b := (R).dir y
  let ξ := coneAdd a b
  have h : pairing ξ ξ ≤ dist (coneAdd x y) 0 * dist ξ 0 := by
    have hh := sun_pair_bound hx hy hv (coneAdd a b)
    change pairing a _ + pairing b _ ≤ _ at hh
    rw [pairing_comm, pairing_comm b, pairing_coneAdd_left, pairing_coneAdd_right] at hh
    unfold ξ
    rw [pairing_coneAdd_self]
    linarith
  have h' : pairing ξ ξ ≤ pairing (coneAdd x y) (coneAdd x y) := by
    rw [pairing_self] at h
    rw [pairing_self, pairing_self]
    linarith [sq_nonneg (dist (coneAdd x y) 0 - dist ξ 0)]
  simp only [ξ, a, b, pairing_coneAdd_self] at h'
  simp only [pairing_self, SunMap.dir_speed] at h'
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq, dist_sq_eq ((R).dir x) ((R).dir y),
    SunMap.dir_speed, SunMap.dir_speed]
  linarith

public theorem sun_asymptotic (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) (hv : 0 < W.wt v) :
    Tendsto (fun t => dist (W.sun v (dilate t x)) (W.sun v (dilate t y)) / t)
      atTop (𝓝 (dist x y)) := by
  rw [← sun_dir_dist hx hy hv]
  simpa only [SunMap.dir_ray] using!
    Tits.tendsto_ratio ((R).dir x) ((R).dir y) 0 0

end OAI.NumberTheory.Langlands.EN
