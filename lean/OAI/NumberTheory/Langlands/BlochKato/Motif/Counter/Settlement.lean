module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Cutoff.Counts
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Samples

/-!
# Settling the pricing interface

D6 pricing proof combines vertical samples,
clamp bounds and fee drop. Choose the samples first (depending on
precision), then apply across arbitrary fresh charts of sufficient width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
variable [T2Space G] [SecondCountableTopology G] [Uncountable J] [NoMinOrder J]
variable [DivisorTheory] [MatchPricing]

theorem Hall.law {T : Stage G J S} {k} (h : Hall T k) : Law T k where
  expansion {M s} req {Q H D} enc := Desk.expansion ⟨h, req, enc⟩
  crop {M s} req {ε} hε := by
    let η := ε / (Fintype.card M.ι + 2 : ℝ)
    have pos : 0 < η := by unfold η; positivity
    have e : (Fintype.card M.ι + 2 : ℝ) * η = ε :=
      mul_div_cancel₀ _ (by positivity)
    have hn : (Fintype.card M.ι : ℝ) * η ≤ ε := by linarith
    have he : η < ε := by
      have : 0 ≤ (Fintype.card M.ι : ℝ) * η := by positivity
      linarith
    filter_upwards [sample_crops T.slots req.fits pos, self_mem_nhdsWithin]
      with c hs hc
    obtain ⟨z, rfl, g⟩ := hs
    change 0 < z.mass at hc
    refine ⟨z, rfl, ?_⟩
    intro Q H D enc room i early clear
    have o : Cutoff T k M s Q H D i z := ⟨⟨h, req, enc⟩, early, clear, room⟩
    constructor
    · rw [MP.mass_single]
      exact o.price g he.le hn
    · intro B d
      have x : z ≠ 0 := by rintro rfl; simp at hc
      have cB := d i (Finsupp.mem_support_iff.mpr (by simpa))
      simp_rw [MP.mass_single]
      exact o.lossless g he hc B cB

theorem pricing [Stabilization] : Pricing where
  law T k hT hsat hp := by
    have g := Stabilization.priced T hT
    exact Hall.law ⟨g, ⟨g.seams, hsat⟩, hp⟩

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
