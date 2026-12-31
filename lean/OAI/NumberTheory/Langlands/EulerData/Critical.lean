module

public import OAI.NumberTheory.Langlands.GRH
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Critical strip consequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

variable {F : Type} [Field F] [NumberField F] {D : EulerData F}
    {m b : ℝ → ℕ}

theorem AnalyticLaw.grh (h : D.AnalyticLaw (signedSpectrum m b)) : D.GRH where
  continuation := h.continuation
  zeros s hs := by
    rw [h.ord, signedSpectrum] at hs
    split_ifs at hs with he
    · exact he
    · omega
    · omega

/-- In particular the conclusion in terms of `L`, the finite part. -/
theorem GRH.zero_L (h : D.GRH) (ht : D.Tempered) {s : ℂ} (hs : 0 < s.re)
    (hz : 0 < D.L.ord s) : s.re = 1 / 2 :=
  h.zeros s (by rwa [ht.ord_completed hs])

open Complex in
theorem AnalyticLaw.central (h : D.AnalyticLaw (signedSpectrum m b)) (ht : D.Tempered)
    (t : ℝ) : D.L.ord (1 / 2 + I * t) = m t := by
  rw [← ht.ord_completed (by simp), h.ord]
  simp [signedSpectrum]


theorem AnalyticLaw.off_line (h : D.AnalyticLaw (signedSpectrum m b)) (ht : D.Tempered)
    {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (he : s.re ≠ 1 / 2) :
    D.L.ord s = 0 := by
  rw [← ht.ord_completed hs, h.ord]
  rw [signedSpectrum, ite_eq_right he]
  simp [hs.ne', hs'.ne]

theorem AnalyticLaw.strip_zero (h : D.AnalyticLaw (signedSpectrum m b)) (ht : D.Tempered)
    {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hz : D.L s = 0) :
    s.re = 1 / 2 :=
  by_contra fun he ↦ (MerUnits.ord_eq_zero_iff _ _).mp (h.off_line ht hs hs' he) hz

theorem AnalyticLaw.strip_analytic (h : D.AnalyticLaw (signedSpectrum m b)) (ht : D.Tempered) :
    AnalyticOnNhd ℂ D.L {s | 0 < s.re ∧ s.re < 1} := by
  rintro s ⟨hs,hs'⟩
  rw [← MerUnits.ord_nonneg_iff, ← ht.ord_completed hs, h.ord, signedSpectrum]
  split
  · exact_mod_cast Nat.zero_le _
  · simp [hs.ne', hs'.ne]


end OAI.NumberTheory.Langlands.EulerData
