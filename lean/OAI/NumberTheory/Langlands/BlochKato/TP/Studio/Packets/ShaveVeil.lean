module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Shave

/-!
# Paying for a shave
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

variable (P : Packets G)

theorem veil_bound {T : ℝ} {z : TimeGroup G} (hz : |z.1.toAdd| ≤ T) :
    exp (-(5*T)) ≤ P.veil z := by
  rw [P.veil.via_bal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.veil_bal _) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  unfold cone
  exact Real.exp_le_exp.mpr (by
    linarith [abs_nonneg z.1.toAdd, le_abs_self z.1.toAdd])

variable [IsTopologicalGroup G] [CompactSpace G]

theorem shave_compact {p : Seam G} (hc : HasCompactSupport p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ q, Seam.Shaved δ p q ∧ p ≤ q + ε • P.veil := by
  obtain ⟨T, hT⟩ := Seam.exists_box hc
  obtain ⟨q, hq⟩ := p.shaved (δ := ε * exp (-(5*T))/2)
    (half_pos (mul_pos hε (Real.exp_pos _)))
  refine ⟨_, q, hq, fun z => ?_⟩
  by_cases hz : p z = 0
  · rw [hz]
    exact add_nonneg (hq.nonneg z) (mul_nonneg hε.le (P.veil_nonneg z))
  · refine (hq.near z).trans (add_le_add le_rfl (le_trans ?_
      (mul_le_mul_of_nonneg_left (P.veil_bound (hT z hz)) hε.le)))
    exact le_of_eq (by ring)

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
