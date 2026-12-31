module

public import OAI.NumberTheory.Langlands.BlochKato.OpticsReplica
public import OAI.Analysis.Langlands.WeakMean

/-!
# Bounded weak-* ultralimits on the phase space

Convenience for the solar replica construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open Analysis.Langlands

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


abbrev InBounds := WeakMean.Bdd UFrame.omega.ultra μ

structure Capture (F : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop where
  bdd : InBounds μ F
  weak : WeakMean.Weak UFrame.omega.ultra (fun _ => Bill.chosen μ) F f

abbrev capture [SigmaFinite μ] :=
  weakMean UFrame.omega.ultra (fun _ => Bill.chosen μ)

variable {μ} {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ}

lemma inBounds_of_majorant {c : ℕ → ℝ} {C : ℝ} (hc : Tendsto c UFrame.omega.f (𝓝 C))
    (h : ∀ᶠ n in UFrame.omega.f, ∀ᵐ ω ∂μ, |F n ω| ≤ c n) : InBounds μ F :=
  ⟨_, (h.and (hc.eventually (ge_mem_nhds (show C < C + 1 by simp)))).mono
    fun _ ⟨h₁,h₂⟩ => h₁.mono fun _ h => h.trans h₂⟩

lemma Capture.of_bounds [SigmaFinite μ] (h : InBounds μ F) :
    Capture μ F (capture μ F) := ⟨h, WeakMean.weak _ h⟩

lemma Capture.add (hf : Capture μ F f) (hg : Capture μ G g) :
    Capture μ (fun n ω => F n ω + G n ω) (fun ω => f ω + g ω) :=
  ⟨hf.bdd.add hg.bdd, hf.weak.add hg.weak⟩

lemma Capture.sub (hf : Capture μ F f) (hg : Capture μ G g) :
    Capture μ (fun n ω => F n ω - G n ω) (fun ω => f ω - g ω) :=
  ⟨hf.bdd.sub hg.bdd, hf.weak.sub hg.weak⟩

lemma Capture.const_mul (hf : Capture μ F f) (a : ℝ) :
    Capture μ (fun n ω => a * F n ω) (fun ω => a * f ω) := by
  refine ⟨?_, hf.weak.smul a⟩
  obtain ⟨C, h⟩ := hf.bdd
  exact ⟨|a| * C, h.mono fun n hn => hn.mono fun ω h => (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))⟩

lemma Capture.divide (hf : Capture μ F f) (a : ℝ) :
    Capture μ (fun n ω => F n ω / a) (fun ω => f ω / a) := by
  simpa only [div_eq_inv_mul] using hf.const_mul (a⁻¹)

lemma Capture.congr (hf : Capture μ F f) (h : f =ᵐ[μ] g) : Capture μ F g := by
  refine ⟨hf.bdd, ?_, ?_⟩
  · exact fun ht => (hf.weak.integrable ht).congr (h.mul .rfl)
  · intro t ht
    simpa only [integral_congr_ae (show f * t =ᵐ[μ] g * t from h.mul .rfl)] using hf.weak.tendsto ht

lemma Capture.mono [SigmaFinite μ] (hf : Capture μ F f) (hg : Capture μ G g)
    (h : ∀ᶠ n in UFrame.omega.f, ∀ᵐ ω ∂μ, F n ω ≤ G n ω) : ∀ᵐ ω ∂μ, f ω ≤ g ω :=
  hf.weak.mono hg.weak (hg.bdd.sub hf.bdd) h

lemma Capture.eq_of_eq [SigmaFinite μ] (hf : Capture μ F f) (hg : Capture μ G g)
    (h : ∀ᶠ n in UFrame.omega.f, F n =ᵐ[μ] G n) : f =ᵐ[μ] g :=
  hf.weak.congr hg.weak h

lemma Capture.constant (hmeas : AEMeasurable f μ)
    {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Capture μ (fun _ => f) f :=
  ⟨⟨C, Eventually.of_forall (fun _ => h)⟩,
    WeakMean.weak_const fun _ ht => ht.bdd_mul hmeas.aestronglyMeasurable h⟩

lemma Capture.limit {c : ℕ → ℝ} {a : ℝ} (h : Tendsto c UFrame.omega.f (𝓝 a)) :
    Capture μ (fun n _ => c n) (fun _ => a) := by
  refine ⟨inBounds_of_majorant h.abs (Eventually.of_forall fun _ => .of_forall fun _ => le_rfl),
    fun ht => ht.const_mul a, ?_⟩
  intro t ht
  simp only [Pi.mul_apply, integral_const_mul]
  exact (h.mul_const _).congr fun n => by
    rw [← integral_const_mul, ← (Bill.chosen μ).integral (ht.const_mul _)]
    rfl

lemma InBounds.test (hb : InBounds μ F) (hm : ∀ n, AEMeasurable (F n) μ)
    {t} (ht : Integrable t μ) : ∀ᶠ n in UFrame.omega.f, Integrable (F n * t) μ := by
  obtain ⟨_, h⟩ := hb
  exact h.mono fun n hn => ht.bdd_mul (hm n).aestronglyMeasurable hn

lemma Capture.weakly (hf : Capture μ F f) (hm : ∀ n, AEMeasurable (F n) μ) :
    Weakly μ UFrame.omega.f F f := by
  intro t ht
  simpa only [mul_comm (t _)] using hf.weak.tendsto_integral ht (hf.bdd.test hm ht)

lemma Capture.of_weakly (hw : Weakly μ UFrame.omega.f F f)
    (hb : InBounds μ F) (hm : ∀ n, AEMeasurable (F n) μ)
    (hmeas : AEMeasurable f μ) {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    Capture μ F f := by
  refine ⟨hb, fun ht => ht.bdd_mul hmeas.aestronglyMeasurable h, ?_⟩
  intro t ht
  have := hw t ht
  simp only [mul_comm (t _)] at this
  exact this.congr' ((hb.test hm ht).mono fun n hn => ((Bill.chosen μ).integral hn).symm)

end OAI.NumberTheory.Langlands.BlochKato.Eye
