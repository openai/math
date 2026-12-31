module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap

/-!
# Paying erosion by a set
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory Filter TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem OverlapLaw.erode_set {μ : Measure (TimeGroup G)} {m : ℝ}
    {O : ℝ → ℝ → Profile G → Profile G → ℝ} (h : OverlapLaw μ m O)
    {A E : Profile G} {w : ℝ} (hA : A.mass ≤ w) (hE : E.mass ≤ w)
    {s : Set (TimeGroup G)} (hs : IsCompact s)
    {r c : ℝ} (hr : 0 ≤ r) (hm : ENNReal.ofReal r ≤ μ s)
    (hc : 0 ≤ c)
    (he : 0 < c → ∀ a z, 0 < A a → z ∈ s → A a + c / scale a ≤ E (a * z)) :
    O w (r*c) A E = (r*c) * (m*A.mass) := by
  let U := Profile.strip hs.measurableSet hs.closure c.toNNReal
  refine h.erode (U:=U) ?_ hA hE (mul_nonneg hr hc) ?_
  · intro a z ha hz
    simp only [U,Profile.coe_strip,Real.coe_toNNReal _ hc, Set.indicator] at hz ⊢
    split at hz
    · rw [ite_eq_left ‹_›]; exact he hz a z ha ‹_›
    · exact (lt_irrefl _ hz).elim
  · rw [Profile.fee_strip,mul_comm r, ENNReal.ofReal_mul hc]
    exact mul_le_mul' le_rfl hm

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
