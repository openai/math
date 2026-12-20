module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Correct
import OAI.NumberTheory.RankCircuits.Cash

/-! Long walks in a sequence of stages, before assigning integral labels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

variable {β a r H c : ℝ}

namespace Kit

def cost (P : Pack) (i : Fin 3) : ℝ :=
  P.av fun z => (coef (nearest z.2) i - coef z.2 i)^2

lemma cost_le {K : Kit} {P : Pack} {i : Fin 3}
    (hc : P.ae (Cube 1)) (hη : 0 < K.η) (hp : P.prob (K.inside i) ≤ K.η) :
    cost P i ≤ K.η + K.η^2 := by
  apply le_trans _ (add_le_add hp (le_refl _))
  conv => rhs; rhs; rw [← P.av_const (K.η^2)]
  rw [Pack.prob, ← Pack.av_add]
  refine P.mono fun z hz => ?_
  rw [coef_nearest]
  simp only [inside, decide_eq_true_eq]
  have hb := hc z hz i
  split <;> split <;> cash

end Kit

/-- Success before rounding. -/
structure Terminal (β a : ℝ) (P : ℕ → Pack) : Prop where
  center (n : ℕ) : (P n).Centered
  fourth : ∃ b, ∀ n i j, (P n).av (fun z => z.1 i j ^ 4) ≤ b
  cube (n : ℕ) : (P n).ae (Cube 1)
  limit (t : Test) : Tendsto (fun n => (P n).test β t) atTop (𝓝 (target a t))
  close (i : Fin 3) : Tendsto (fun n => Kit.cost (P n) i) atTop (𝓝 0)

namespace Runs

variable {K : ℕ → Kit} (h : Runs β a r H c K)
include h

lemma stage (n : ℕ) :
    ∃ P, (K n).Reach P ∧ P.Centered ∧ P.ae (Cube 1) ∧
      (∀ i j, P.fourth i j ≤ Kit.growth r H * (2*r)) ∧
      ((K n).Speed r H c →
        (∀ i, Kit.cost P i ≤ (K n).η + (K n).η^2) ∧
        ∀ t, |P.test β t - target a t| ≤
          (K n).err r c (fun Q => Q.test β t) (target a t)) := by
  have hr := h.r_pos
  have hg := Kit.growth_pos hr h.H_pos
  by_cases hs : (K n).Speed r H c
  · obtain ⟨L,hL⟩ := hs.long (h.works n) hr h.H_pos
    obtain ⟨M,hM⟩ := Kit.Correct.stop L hs (h.works n) h.c_pos
    refine ⟨M.P,M.reach,M.center,M.cube,?_,fun _ =>
      ⟨fun i => Kit.cost_le M.cube hs.η_pos (hM i),
        fun t => M.error hL hs.q_pos h.c_pos (Adds.test β t) _⟩⟩
    intro i j
    rw [M.fourth]
    exact (L.fourth i j).trans (mul_le_mul_of_nonneg_left (L.total hs.q_pos) hg.le)
  · obtain ⟨P,hP,hb⟩ := (h.works n).seed
    refine ⟨P,hP,hb.center,?_,?_,fun hs' => absurd hs' hs⟩
    · intro z hz i
      simp [hb.ae z hz, coef_zero]
    · intro i j
      simp [Pack.fourth, hb.av]
      positivity

lemma err_lim (t : Test) :
    Tendsto (fun n => (K n).err r c (fun Q => Q.test β t) (target a t)) atTop (𝓝 0) := by
  have hc := (tendsto_finsetSum Finset.univ (fun i _ => (h.c_lim i t).abs)).const_mul (3/c)
  have hb := (h.b_lim t).abs.const_mul r
  have ha := h.a_lim t
  have ha' := (h.q_lim.mul ha.abs).add (((ha.const_mul r).sub_const (target a t)).abs)
  simpa [Kit.err, mul_div_cancel₀ _ h.r_pos.ne'] using hc.add (hb.add ha')

lemma terminal :
    ∃ P, (∀ n, (K n).Reach (P n)) ∧ Terminal β a P := by
  choose P hP hcenter hcube hfour hfinal using h.stage
  refine ⟨P,hP,hcenter,⟨_,hfour⟩,hcube,?_,?_⟩
  · intro t
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ (h.err_lim t))
    filter_upwards [h.speed] with n hs
    simpa only [Real.dist_eq] using (hfinal n hs).2 t
  · intro i
    have heta : Tendsto (fun n => (K n).η + (K n).η ^ 2) atTop (𝓝 0) := by
      simpa using h.η_lim.add (h.η_lim.pow 2)
    exact squeeze_zero' (.of_forall (fun n => (P n).positive (fun _ _ => sq_nonneg _)))
      (h.speed.mono fun n hs => (hfinal n hs).1 i) heta

end Runs
end OAI.NumberTheory.BSD.C11.E.Walk
