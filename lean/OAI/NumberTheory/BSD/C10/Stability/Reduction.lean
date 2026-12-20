module
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.Prob.Penalty.Approx

/-!
# Whole spectator: reduction to a template bound

To prove vertical stability, it suffices by grid rules and continuity to
prove a bound for each *template* in the product and left *template* targets.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Rect.Grid
open HeckeWeil.AR Filter Topology

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

theorem pressure_left_le (g : R.Grid D E F) (he : E.d ⊤ = 0)
    (t : ℝ) (p : Penalty L) :
    D.pressure t p * total M ≤ F.pressure t (p.push R.left) := by
  rcases (total_nonneg (L := M)).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact F.pressure_nonneg ..
  rw [← le_div_iff₀ h]
  apply D.pressure_le
  intro a ha
  rw [le_div_iff₀ h]
  apply le_of_eq_of_le _ (F.le_pressure (g.reg_left ha) t _)
  rw [g.d_left ha, he, len_left, ← R.box_top_right, cost_push_left, total]
  ring


theorem pressure_left_of_dense (g : R.Grid D E F) (he : E.d ⊤ = 0)
    (s : Set L) (u : Set P)
    (hu : ∀ a, F.reg a → ∃ f : ℕ → P, (∀ n, f n ∈ u) ∧
      Tendsto f atTop (𝓝 a) ∧ Tendsto (F.d ∘ f) atTop (𝓝 (F.d a)))
    (t : ℝ) (p : Penalty L) (hp : ∀ a ∈ p, a ∈ closure s)
    (h : 0 < total M → ∀ q : Penalty L, (∀ a ∈ q, a ∈ s) → ∀ b ∈ u,
      F.d b + t * len b - (q.push R.left).cost b ≤ D.pressure t q * total M) :
    F.pressure t (p.push R.left) = D.pressure t p * total M := by
  apply le_antisymm _ (g.pressure_left_le he t p)
  rcases (total_nonneg (L := M)).eq_or_lt with h0|h0
  · have hP : total P = 0 :=
      R.len_top.trans (by unfold total at h0; rw [← h0, mul_zero])
    rw [← h0, mul_zero]
    apply F.pressure_le
    intro a _
    rw [len_eq_zero.mp (le_antisymm ((len_le_total a).trans_eq hP) (len_nonneg a))]
    simp
  obtain ⟨r, hr, ht⟩ := Penalty.seq_closure hp
  have ht' (a) (ha : a ∈ p) :
      Tendsto (fun n => R.left (r n a)) atTop (𝓝 (R.left a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_d1, d1_left]
    simpa [dist_eq_d1] using
      (tendsto_iff_dist_tendsto_zero.mp (ht a ha)).mul_const (len (⊤ : M))
  refine le_of_tendsto_of_tendsto' (F.pressureAx.tendsto_push t p ht')
    ((D.pressureAx.tendsto_push_id t p ht).mul_const _) fun n => ?_
  rw [← Penalty.push_push]
  apply F.pressure_le
  intro a ha
  obtain ⟨f,hf,htf,hd⟩ := hu a ha
  refine le_of_tendsto'
    ((hd.add (((continuous_len.tendsto _).comp htf).const_mul _)).sub
      ((Penalty.continuous_cost _ |>.tendsto _).comp htf)) fun k => ?_
  exact h h0 _ (hr n) _ (hf k)

end OAI.NumberTheory.BSD.Rect.Grid
