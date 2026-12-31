module

public import OAI.Analysis.Langlands.AgeBasic

/-!
# Cutting down to a clopen set of labels
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Multiplicative

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [CompactSpace G] [BorelSpace G] in
theorem shift_mem_clopen (P : Path G) (t a b z) {s : Set (TimeGroup G)} (hs : IsClopen s) :
    shift P t a b z ∈ s ↔ z ∈ s := by
  have h : Continuous (fun t => shift P t a b z) := by
    cases b <;> dsimp [shift] <;> fun_prop
  have h0 : shift P 0 a b z = z := by simp [shift]
  suffices t ∈ (fun t => shift P t a b z) ⁻¹' s ↔ (0 : ℝ) ∈ (fun t => shift P t a b z) ⁻¹' s by
    simpa [h0] using this
  rcases isClopen_iff.mp (hs.preimage h) with h | h <;> simp only [h] <;> simp

theorem Modulus.indicator {F : TimeGroup G → ℝ} {P : Path G} {B : ℝ}
    (h : Modulus F P B) (i : Integrable F (kappa G)) {s} (hs : IsClopen s) :
    Modulus (s.indicator F) P B := by
  intro t a b ht
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (int_delta i P t a b) (ae_of_all _ fun z => ?_)) (h t a b ht)
  dsimp only
  by_cases hz : z ∈ s
  · rw [indicator_of_mem ((shift_mem_clopen P t a b z hs).mpr hz), indicator_of_mem hz]
  · rw [indicator_of_notMem (mt (shift_mem_clopen P t a b z hs).mp hz), indicator_of_notMem hz]
    rw [sub_self, norm_zero]; exact norm_nonneg _

theorem Regular.indicator {F : TimeGroup G → ℝ} (h : Regular F) {s} (hs : IsClopen s) :
    Regular (s.indicator F) where
  measurable := h.measurable.indicator hs.isOpen.measurableSet
  ae_cont := by
    filter_upwards [h.ae_cont] with z hz
    by_cases hm : z ∈ s
    · apply hz.congr_of_eventuallyEq
      filter_upwards [hs.isOpen.mem_nhds hm] with y hy
      exact indicator_of_mem hy _
    · apply continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [hs.compl.isOpen.mem_nhds hm] with y hy
      exact indicator_of_notMem hy _
  bound := by
    obtain ⟨C, hC, b⟩ := h.bound
    refine ⟨C, hC, fun z => le_trans ?_ (b z)⟩
    by_cases hz : z ∈ s <;> simp [hz]
  modulus P := by
    obtain ⟨B, hB, m⟩ := h.modulus P
    exact ⟨B, hB, m.indicator h.integrable hs⟩

variable {s : Set G}

/-- Cut down to a clopen set of labels. -/
def mask (f : Age G) (hs : IsClopen s) : Age G :=
  mk ((Prod.snd ⁻¹' s).indicator f) (by
    have h := f.regular.indicator (hs.preimage continuous_snd)
    convert h using 1
    ext z
    by_cases hz : z.2 ∈ s <;> simp [sig, signal, hz])

theorem mask_apply (f : Age G) (hs : IsClopen s) (z) :
    f.mask hs z = (Prod.snd ⁻¹' s).indicator f z := rfl

theorem sig_mask (f : Age G) (hs : IsClopen s) :
    (f.mask hs).sig = (Prod.snd ⁻¹' s).indicator f.sig := by
  ext z
  by_cases hz : z.2 ∈ s <;> simp [sig, signal, mask_apply, hz]

@[simp] theorem mask_zero (hs : IsClopen s) : (0 : Age G).mask hs = 0 := by
  ext; simp [mask_apply]

theorem mask_mono (hs : IsClopen s) : Monotone fun f : Age G => f.mask hs := by
  intro f g h z
  change f.mask hs z ≤ g.mask hs z
  by_cases hz : z.2 ∈ s
  · simpa [mask_apply, hz] using! h z
  simp [mask_apply, hz]

theorem mask_nonneg {f : Age G} (hf : 0 ≤ f) (hs : IsClopen s) : 0 ≤ f.mask hs :=
  (mask_zero hs).ge.trans (mask_mono hs hf)

theorem mask_le {f : Age G} (hf : 0 ≤ f) (hs : IsClopen s) : f.mask hs ≤ f := by
  intro z
  change f.mask hs z ≤ f z
  by_cases hz : z.2 ∈ s
  · simp [mask_apply, hz]
  simpa [mask_apply, hz] using! hf z

end OAI.Analysis.Langlands.Age
