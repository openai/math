module
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Levels

variable (g : Levels) {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

private lemma expand_pair {d : ℝ} (hJump : ∀ i, g.jump i = d)
    {U V : Fin g.n → Obj X} (hU : Antitone U) (hV : Antitone V) :
    pair (g.flag U) (g.flag V) =
      (g.lo * (g.lo * rate X + d * ∑ j, len (V j)) + d * (g.lo * ∑ i, len (U i))) +
      d ^ 2 * ∑ i, ∑ j, len (U i ⊓ V j) := by
  have e (a : Obj X) : pair (ind a) (g.flag V) =
      g.lo * len a + d * ∑ j, len (a ⊓ V j) := by
    rw [pair_comm, (g.supports_flag V).pair_ind_eq, Finset.mul_sum]
    simp_rw [hJump, g.cut_flag hV, inf_comm a]
  rw [(g.supports_flag U).pair_eq, (g.supports_flag V).len_eq]
  simp_rw [hJump, g.cut_flag hU, e, g.cut_flag hV, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma dist_flag_of_jump_eq {d : ℝ} (hd : 0 ≤ d) (hJump : ∀ i, g.jump i = d)
    {U V : Fin g.n → Obj X} (hU : Antitone U) (hV : Antitone V)
    (hLen : ∀ i, len (U i) = len (V i)) :
    dist (g.flag U) (g.flag V) =
      d * Real.sqrt (2 * ∑ i, ∑ j, (len (U i ⊓ U j) - len (U i ⊓ V j))) := by
  have hLen₂ (i j) : len (U i ⊓ U j) = len (V i ⊓ V j) := by
    rcases le_total i j with h|h
    · rw [inf_eq_right.mpr (hU h), inf_eq_right.mpr (hV h), hLen]
    · rw [inf_eq_left.mpr (hU h), inf_eq_left.mpr (hV h), hLen]
  rw [← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg d)]
  congr 1
  rw [dist_sq_eq, ← pair_self, ← pair_self,
    expand_pair g hJump hU hU, expand_pair g hJump hV hV, expand_pair g hJump hU hV]
  simp_rw [hLen, hLen₂, Finset.sum_sub_distrib]
  ring

end OAI.NumberTheory.ShaFiniteness.Levels
