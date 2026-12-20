module
public import OAI.NumberTheory.RankCircuits.NSA.Range

public section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth

variable {G : Scale} {f : ℕˢ → G.R}

theorem Legal.has_step (l : Legal f) : ∃ i < horizonN, f (i+1) ≤ f i := by
  obtain ⟨g,e⟩ := l.approxNat (n := horizonN) (by change horizonH ≼ₐ[_] _; trop)
  have h : 0 < (horizonN : ℝˢ) := by change 0 < horizonH; trop
  obtain ⟨i,hi,p⟩ : ∃ i < horizonN,
      g (i+1) - g i ≤ (g horizonN - g 0) / horizonH := by
    unfold horizonH
    standardize with h
    by_contra! u
    have hn : 0 < capture := by exact_mod_cast h
    have := Finset.sum_lt_sum_of_nonempty (show (Finset.range capture).Nonempty from ⟨0, Finset.mem_range.mpr hn⟩)
      (fun i hi => u i (Finset.mem_range.mp hi))
    rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ h.ne'] at this
    exact lt_irrefl _ this
  refine ⟨i,hi,?_⟩
  rtrop only [p,e i hi.le,e (i+1) (by standardize with hi; exact hi),
    e horizonN le_rfl,e 0 (by standardize; omega),G.below]

end OAI.NumberTheory.RankCircuits.NSA
