module

public import OAI.LieTheory.Langlands.DominatedJets.Parametric
public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.LieTheory.Langlands.JetDeriv
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Integrating differentiable functions on a Lie group
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open _root_.MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Local integral domination of jets, in the centered exponential charts. -/
structure DominatedLeftJets (μ : Measure α) (n : WithTop ℕ∞) (f : α → G → F) : Prop where
  isC : ∀ᵐ a ∂μ, IsC n (f a)
  measurable : ∀ g, AEStronglyMeasurable (fun a => f a g) μ
  bound (d : ℕ) (hd : d ≤ n) (g : G) :
    ∃ s ∈ 𝓝 g, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ s, ∀ i ≤ d, ‖leftJet i (f a) y‖ ≤ b a

namespace DominatedLeftJets

open NumberTheory.Langlands

variable [IsMatrixLie G]
variable {μ : Measure α} {f : α → G → F} {i : ℕ}

lemma comp_plot (h : DominatedLeftJets μ n f)
    {p : E → G} (hp : ∀ x, PlotAt n p x) :
    DominatedJets μ n (fun a y => f a (p y)) where
  contDiff := h.isC.mono fun _ ha =>
    contDiff_iff_contDiffAt.mpr fun y => ha.comp_plotAt (hp y)
  measurable _ := h.measurable _
  bound d hd x := by
    obtain ⟨C, hc, he⟩ := ((hp x).of_le hd).jet_bound F
    obtain ⟨s, hs, b, hb, hle⟩ := h.bound d hd (p x)
    refine ⟨_, inter_mem ((hp x).1.preimage_mem_nhds hs) (eventually_iff.mp he),
      _, hb.const_mul C, ?_⟩
    filter_upwards [hle, h.isC] with a ha hf y hy i hi
    have h8 := hy.2 (f a) (hf.of_le hd) 1 (b a) (by simpa using ha (p y) hy.1) i hi
    simpa only [one_mul] using h8

lemma integrable (h : DominatedLeftJets μ n f) (g : G) :
    Integrable (fun a => f a g) μ := by
  simpa using (h.comp_plot (plotAt_coord g)).integrable 0

lemma integrable_jet (h : DominatedLeftJets μ n f) (hi : i ≤ n) (g : G) :
    Integrable (fun a => leftJet i (f a) g) μ :=
  (h.comp_plot (plotAt_coord g)).integrable_jet hi 0

lemma isC_integral (h : DominatedLeftJets μ n f) (hn : n ≠ ω) :
    IsC n (fun g => ∫ a, f a g ∂μ) :=
  fun g => (h.comp_plot (plotAt_coord g)).contDiff_integral hn

lemma leftJet_integral (h : DominatedLeftJets μ n f) (hi : i ≤ n) (g : G) :
    leftJet i (fun x => ∫ a, f a x ∂μ) g =
      ∫ a, leftJet i (f a) g ∂μ :=
  (h.comp_plot (plotAt_coord g)).iteratedFDeriv_integral hi 0

end DominatedLeftJets
end OAI.LieTheory.Langlands
