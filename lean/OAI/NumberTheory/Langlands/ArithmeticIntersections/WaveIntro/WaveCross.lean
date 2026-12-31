module

public import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveRecover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Cross term in the wave height formula

Bridge for Paper 1 intro, disjoint time intervals. We don't require separation:
just one signal strictly before the other wherever nonzero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveIntro

open LieTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
  {U V : TimeGroup G → ℝ} {W : LieWave G}

def Before (U V : TimeGroup G → ℝ) : Prop :=
  ∀ x y, U x ≠ 0 → V y ≠ 0 → x.1.toAdd < y.1.toAdd

private lemma corr_left (h : Before U V) (z : TimeGroup G) (hz : z.1.toAdd ≤ 0) :
    corr U V z = 0 := by
  by_contra hn
  obtain ⟨x, hx, y, hy, rfl⟩ := corr_support hn
  have := h x⁻¹ y hx hy
  simp at hz this
  linarith

private lemma corr_right (h : Before U V) (z : TimeGroup G) (hz : 0 ≤ z.1.toAdd) :
    corr V U z = 0 := by
  rw [← corr_inv]
  exact corr_left h _ (by simpa)

private lemma corr_supports (h : Before U V ∨ Before V U) :
    (∀ z, corr U V z = 0 ∨ corr V U z = 0) ∧
    ∀ g, corr U V (1, g) = 0 ∧ corr V U (1, g) = 0 := by
  rcases h with h | h
  · exact ⟨fun z => (le_total _ _).imp (corr_left h z) (corr_right h z),
      fun _ => ⟨corr_left h _ le_rfl, corr_right h _ le_rfl⟩⟩
  · exact ⟨fun z => (le_total _ _).imp (corr_right h z) (corr_left h z),
      fun _ => ⟨corr_right h _ le_rfl, corr_left h _ le_rfl⟩⟩

/-- Cross term (in the quadratic part of the formula), also for signed signals. -/
theorem cross (hw : IsWaveForm W) (hu : IsGroupTest U) (hv : IsGroupTest V)
    (h : Before U V ∨ Before V U) :
    Integrable (corr U V) W.Ω ∧
      (W.Lreal (corr (U + V) (U + V)) - W.Lreal (corr U U) - W.Lreal (corr V V)) / 2 =
        ∫ z, corr U V z ∂W.Ω := by
  obtain ⟨hs, hs₀⟩ := corr_supports h
  let C := corr U V + corr V U
  have hC : IsGroupTest C := (hu.corr hv).add (hv.corr hu)
  have he g : C (1, g) = 0 := by simp [C, (hs₀ g).1, (hs₀ g).2]
  obtain ⟨hi, e⟩ := hw.decomp_real hC (by simp [C, corr_inv, add_comm]) (he 1)
  have hd : W.diff C = 0 := by rw [LieWave.diff_eq]; simp [he]
  have hi₁ : Integrable (corr U V) W.Ω := by
    refine hi.mono (hu.corr hv).continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rcases hs z with h' | h' <;> simp [C, h']
  have hi₂ : Integrable (corr V U) W.Ω := by simpa [C] using hi.sub hi₁
  have : W.Ω.IsInvInvariant := ⟨(mapOrZero_eq_self_iff.mp hw.inv_Ω).2⟩
  rw [hd, add_zero] at e
  unfold C at e
  rw [integral_add' hi₁ hi₂, integral_corr_swap V U] at e
  refine ⟨hi₁, ?_⟩
  rw [corr_add hu.isSignal hv.isSignal, ← add_assoc, add_assoc (corr U U),
    hw.Lreal_add ((hu.corr hu).add hC) (hv.corr hv), hw.Lreal_add (hu.corr hu) hC, e]
  ring

/-- Cross term recovered via the heights themselves, in profile notation. -/
theorem height_cross {H : ℝ → Profile G → ENNReal} (hw : IsWaveForm W)
    (hH : HasWaveHeight H W) {f g : Profile G} (hf : Smooth f) (hg : Smooth g)
    (h : Before f.signal g.signal ∨ Before g.signal f.signal)
    {w : ℝ} (hm : (f + g).mass < w) :
    H w f ≠ ⊤ ∧ H w g ≠ ⊤ ∧ H w (f + g) ≠ ⊤ ∧
    Integrable (corr f.signal g.signal) W.Ω ∧
      (H w f).toReal + (H w g).toReal - (H w (f + g)).toReal =
        ∫ z, corr f.signal g.signal z ∂W.Ω := by
  rw [Wave.hasWaveHeight_iff] at hH
  have hs : Smooth (f + g : Profile G) := fun x => (hf x).add (hg x)
  obtain ⟨n, e⟩ := hH _ _ hs hm
  rw [Profile.mass_add] at hm
  obtain ⟨nf, ef⟩ := hH _ w hf (by linarith [g.mass_nonneg])
  obtain ⟨ng, eg⟩ := hH _ w hg (by linarith [f.mass_nonneg])
  obtain ⟨hi, he⟩ := cross hw (Profile.isGroupTest_signal hf) (Profile.isGroupTest_signal hg) h
  refine ⟨nf, ng, n, hi, ?_⟩
  rw [← he, ef, eg, e, Profile.moment_add, Profile.signal_add,
    show ⇑(f.signal + g.signal) = ⇑f.signal + ⇑g.signal from rfl]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveIntro
