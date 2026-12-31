module

public import OAI.Analysis.Langlands.Energy.BoxLaw
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Box law transfer to pulled profiles

The cost upstairs need agree only on pulled profiles (mod null sets).
Endpoints are immaterial, including to Jordanness since discrepancies are
on fixed closed null sets.
-/

public section

namespace OAI.Analysis.Langlands.Energy

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup Set Filter Topology

variable {G G₀ : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
         [Group G₀] [TopologicalSpace G₀]
         {p : G →ₜ* G₀} {x ℓ a : ℝ} {s : Set G₀} {f g : Profile G}

lemma IsBox.nonneg (hf : IsBox p x ℓ a s f) : 0 ≤ a :=
  (f.nonneg 1).trans (hf.le 1)

/-- Equality away from endpoints. -/
lemma IsBox.eq_off (hf : IsBox p x ℓ a s f) (hg : IsBox p x ℓ a s g)
    {z : TimeGroup G} (h₁ : z.1.toAdd ≠ x) (h₂ : z.1.toAdd ≠ x + ℓ) :
    f z = g z := by
  by_cases h : z.1.toAdd ∈ Icc x (x + ℓ) ∧ p z.2 ∈ s
  · have hx : z.1.toAdd ∈ Ioo x (x + ℓ) :=
      ⟨lt_of_le_of_ne h.1.1 h₁.symm, lt_of_le_of_ne h.1.2 h₂⟩
    exact (hf.eq z hx h.2).trans (hg.eq z hx h.2).symm
  · exact (not_not.mp (mt (hf.support z) h)).trans (not_not.mp (mt (hg.support z) h)).symm

variable [CompactSpace G]

lemma isBox_bar (hs : MeasurableSet (p ⁻¹' s)) (ha : 0 ≤ a) :
    IsBox p x ℓ a s (Profile.bar x (x+ℓ) hs a) where
  le z := by
    rw [Profile.coe_bar, max_eq_left ha]
    simp only [indicator]
    split
    exacts [le_rfl, ha]
  eq z hz hs' := (Profile.bar_mem hs a ⟨⟨hz.1, hz.2.le⟩, hs'⟩).trans (max_eq_left ha)
  support z hz := by
    have : z ∈ rect x (x+ℓ) (p ⁻¹' s) := by_contra fun hn => hz (Profile.bar_notMem hs a hn)
    exact ⟨⟨this.1.1.le, this.1.2⟩, this.2⟩

variable [BorelSpace G] [IsTopologicalGroup G]

lemma IsBox.ae_eventuallyEq (hf : IsBox p x ℓ a s f) (hg : IsBox p x ℓ a s g) :
    ∀ᵐ z ∂kappa G, f.toFun =ᶠ[𝓝 z] g.toFun := by
  have h (x : ℝ) : ∀ᵐ z ∂kappa G, ∀ᶠ w in 𝓝 z, w.1.toAdd ≠ x := by
    have : ∀ᵐ z ∂kappa G, z.1.toAdd ≠ x :=
      Measure.quasiMeasurePreserving_fst.ae
        (preserving_toAdd.quasiMeasurePreserving.ae (show ∀ᵐ y ∂volume, y ≠ x by simp [ae_iff]))
    exact this.mono fun z hz => continuous_fst.toAdd.continuousAt.eventually_ne hz
  exact ((h x).and (h (x+ℓ))).mono fun z hz =>
    (hz.1.and hz.2).mono fun _ hw => hf.eq_off hg hw.1 hw.2

lemma IsBox.ae_eq (hf : IsBox p x ℓ a s f) (hg : IsBox p x ℓ a s g) :
    f.toFun =ᵐ[kappa G] g.toFun :=
  (hf.ae_eventuallyEq hg).mono fun _ h => h.eq_of_nhds

lemma IsBox.jordan_of (hf : IsBox p x ℓ a s f) (hg : IsBox p x ℓ a s g)
    (hj : g.Jordan) : f.Jordan :=
  ((hf.ae_eventuallyEq hg).and hj).mono fun _ h => h.2.congr h.1.symm

variable [MeasurableSpace G₀] [BorelSpace G₀]

lemma IsBox.pull (p : G →ₜ* G₀) {g : Profile G₀}
    (hg : IsBox (.id G₀) x ℓ a s g) : IsBox p x ℓ a s (g.pull p) where
  le _ := hg.le _
  eq z := hg.eq (TimeGroup.map p z)
  support z := hg.support (TimeGroup.map p z)

variable [IsCompactLie G₀]

open scoped ENNReal

/-- Transfer of box law. -/
lemma BoxLaw.pull {E : Profile G → ℝ≥0∞} {E₀ : Profile G₀ → ℝ≥0∞}
    (h : BoxLaw E₀ (.id G₀)) (hp : Function.Surjective p)
    (he : ∀ ⦃f : Profile G⦄ ⦃g : Profile G₀⦄,
      f.Jordan → g.Jordan → E₀ g ≠ ⊤ →
      f.toFun =ᵐ[kappa G] (g.pull p).toFun → E f = E₀ g) :
    BoxLaw E p := by
  have desc {x ℓ a s f} (hs : HasThinBoundary s) (hf : IsBox p x ℓ a s f) (hℓ : ℓ ≤ 1) :
      ∃ g, IsBox (.id G₀) x ℓ a s g ∧ E f = E₀ g ∧ f.Jordan ∧ E f ≠ ⊤ := by
    obtain ⟨B, γ, hs⟩ := hs
    let g := Profile.bar x (x+ℓ) hs.measurableSet a
    have hg : IsBox (.id G₀) x ℓ a s g := isBox_bar (p := .id G₀) hs.measurableSet hf.nonneg
    obtain ⟨hgj, hge⟩ := h.regular hs.hasThinBoundary hg hℓ
    have hfj : f.Jordan :=
      hf.jordan_of (hg.pull p) (((kappa_preserving p hp).quasiMeasurePreserving.ae hgj).mono
        fun z hz => hz.comp (map_continuous _).continuousAt)
    have hfg := he hfj hgj hge (hf.ae_eq (hg.pull p))
    exact ⟨g, hg, hfg, hfj, hfg ▸ hge⟩
  refine ⟨fun hs hf hℓ => ?_, fun B γ => ?_, fun M x ℓ a hp hℓ => ?_⟩
  · obtain ⟨_, -, -, hj, he⟩ := desc hs hf hℓ
    exact ⟨hj, he⟩
  · obtain ⟨C, hC, hc⟩ := h.box B γ
    refine ⟨C, hC, fun _ _ _ _ _ hs hf hp hℓ => ?_⟩
    obtain ⟨_, hg, e, -⟩ := desc hs.hasThinBoundary hf hℓ
    rw [e]
    exact hc hs hg hp hℓ
  · obtain ⟨C, hC, hc⟩ := h.mesh M x ℓ a hp hℓ
    refine ⟨C, hC, fun n f hf => ?_⟩
    choose g hg e _ using fun i => desc (M.thin n i).hasThinBoundary (hf i) hℓ
    simp_rw [e]
    exact hc n g hg

end OAI.Analysis.Langlands.Energy
