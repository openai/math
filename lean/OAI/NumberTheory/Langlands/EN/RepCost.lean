module

public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.EN.GoodWorld
import OAI.NumberTheory.Langlands.EN.World.SplitCost
import OAI.NumberTheory.Langlands.EN.RepGroup.RepCenter
import OAI.NumberTheory.Langlands.EN.Motion.MotionKit
import Mathlib.Tactic.Linarith

/-!
# Replication implies split-cost projection inequality

By `World.splitCost_of_minimizer`, it suffices to recognize splitting on
the minimizer. Transport its minimizing property along a partial action.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {V : Type} {W : World K V} [WorldLaw W]
  {A B : Lab K}

namespace RepGroup

variable (R : RepGroup W) (g : R)

lemma J_act (p : RefSite V)
    (x : State W.gen (A.prod B)) (y : State (W.geo p) (A.prod B)) :
    (W.sunAt p).J ((R.act g .gen).left x) ((R.act g p).left y) = (W.sunAt p).J x y := by
  refine ((W.sunAt p).J_of_dist_sq (W.sunAt p) (R.act g .gen).left (R.act g p).left 1
    ((R.lawful g _).left_zero ..) ?_ ?_ ?_ x y).trans (one_mul _)
  · intro _ _; rw [one_mul]
    exact congrArg (· ^ 2) ((R.lawful g .gen).dist_left ..)
  · intro _ _; rw [one_mul, (R.lawful g p).dist_left]
  · cases p with
    | gen => intro; rfl
    | loc v => exact (R.preserves g).sun v

lemma cost_act (S : RefSpec V) (z : W.Refs S (A.prod B)) (x : State W.gen (A.prod B)) :
    W.cost S (fun i => (R.act g _).left (z i)) ((R.act g .gen).left x) = W.cost S z x := by
  simp only [W.cost_def, (R.preserves g).height, R.J_act]


lemma minimizer_act {S : RefSpec V} (hs : S.Valid W.wt) (z : W.Refs S (A.prod B)) :
    W.minimizer S (fun i => (R.act g _).left (z i)) = (R.act g .gen).left (W.minimizer S z) := by
  apply IsHN.hn_eq
  refine (W.isHN hs z).isometry (R.act g .gen).left ?_ (R.lawful g .gen).dist_left
    ((R.lawful g .gen).left_zero ..) (R.cost_act g S z)
  intro y
  refine ⟨(R.act g⁻¹ .gen).left y, ?_⟩
  rw [← Motion.mul_left, ← Pi.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end RepGroup


theorem RepApprox.toSplitCost {s b F} (h : RepApprox W s b F) (hg : .gen ∈ s) :
    SplitCost W := by
  refine W.splitCost_of_minimizer ?_
  intro S hs A B z hz
  choose u v huv using hz
  let x := W.minimizer S z
  suffices x = splitProj x from ⟨_, _, this⟩
  symm
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  have hc : 0 < 1 + ∑ i, S.w i := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => hs.nonneg i)
  let δ := ε / (1 + ∑ i, S.w i)
  obtain ⟨R, _, hu, _, hx⟩ := h δ (div_pos hε hc)
    _ S.site (fun _ => A) u
    Unit (fun _ => .gen) (fun _ => hg) (fun _ => A) (fun _ => B) (fun _ => x)
  have hm (g : R) : dist ((R.act g .gen).left x) x ≤ (∑ i, S.w i) * δ := by
    unfold x
    rw [← R.minimizer_act g hs, Finset.sum_mul]
    refine (W.dist_minimizer_le hs _ z).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [huv, (R.lawful g _).left_tens, dist_tens_tens_right]
    exact mul_le_mul_of_nonneg_left (hu i g) (hs.nonneg i)
  have h₁ : dist (splitProj x) (R.center .gen x) ≤ δ := (dist_comm ..).trans_le (hx ())
  exact (dist_triangle _ (R.center .gen x) _).trans <|
    (add_le_add h₁ (R.dist_center_le .gen x x hm)).trans <| by
      have := div_mul_cancel₀ ε hc.ne'
      unfold δ
      linarith

end OAI.NumberTheory.Langlands.EN
