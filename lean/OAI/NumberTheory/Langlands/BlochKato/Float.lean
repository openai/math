module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Weak-star testing through a phase change
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open MeasureTheory Filter Topology

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

lemma memLp_top_pull {f : Y → ℝ} (hf : MemLp f ⊤ ν) {r}
    (hr : Measure.QuasiMeasurePreserving r μ ν) :
    MemLp (fun x => f (r x)) ⊤ μ := by
  erw [MemLp, eLpNorm_exponent_top (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hr)]
  exact (eLpNormEssSup_le_of_ae_enorm_bound (hr.ae ae_le_eLpNormEssSup)).trans_lt
    (by rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf)

private lemma transfer_positive [SigmaFinite ν]
    {r} (hr : Measure.QuasiMeasurePreserving r μ ν)
    {g : X → ℝ} (hg : Integrable g μ) :
    ∃ w, Integrable w ν ∧
      ∀ f : Y → ℝ, MemLp f ⊤ ν →
        ∫ x, max (g x) 0 * f (r x) ∂μ = ∫ y, w y * f y ∂ν := by
  let σ := μ.withDensity (fun x => ENNReal.ofReal (g x))
  let τ := σ.map r
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hg.2
  have ha : τ ≪ ν :=
    ((withDensity_absolutelyContinuous μ _).map hr.1).trans hr.2
  refine ⟨fun y => (τ.rnDeriv ν y).toReal, ?_, ?_⟩
  · simpa using (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (μ := τ) 1)
  · intro f hf
    rw [integral_toReal_rnDeriv_mul ha]
    change _ = ∫ y, f y ∂(σ.map r)
    rw [integral_map hr.1.aemeasurable (hf.aestronglyMeasurable.mono_ac ha)]
    unfold σ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [smul_eq_mul, ENNReal.toReal_ofReal']

lemma int_mul_top {g f : X → ℝ} (hg : Integrable g μ) (hf : MemLp f ⊤ μ) :
    Integrable (fun x => g x * f x) μ :=
  (memLp_one_iff_integrable.mpr hg).integrable_mul hf

lemma transfer_test [SigmaFinite ν]
    {r} (hr : Measure.QuasiMeasurePreserving r μ ν)
    {g : X → ℝ} (hg : Integrable g μ) :
    ∃ w, Integrable w ν ∧
      ∀ f : Y → ℝ, MemLp f ⊤ ν →
        ∫ x, g x * f (r x) ∂μ = ∫ y, w y * f y ∂ν := by
  obtain ⟨p,hp,h⟩ := transfer_positive hr hg
  obtain ⟨n,hn,i⟩ := transfer_positive hr hg.neg
  refine ⟨fun y => p y - n y,hp.sub hn,fun f hf => ?_⟩
  simp only [sub_mul]
  have hr' := memLp_top_pull hf hr
  rw [integral_sub (int_mul_top hp hf) (int_mul_top hn hf),
    ← h f hf, ← i f hf, ← integral_sub (int_mul_top hg.pos_part hr')
      (int_mul_top hg.neg.pos_part hr')]
  simp [← sub_mul]

/-- Bounded functions with weak-star convergence, at some scale. -/
structure Floats (μ : Measure X) (l : Filter I) (s : I → ℝ)
    (f : I → X → ℝ) (u : X → ℝ) : Prop where
  start (i) : MemLp (f i) ⊤ μ
  stop : MemLp u ⊤ μ
  test (w) (hw : Integrable w μ) :
    Tendsto (fun i => s i * ∫ x, w x * f i x ∂μ) l (𝓝 (∫ x, w x * u x ∂μ))

namespace Floats

variable {l : Filter I} {s : I → ℝ} {f g : I → X → ℝ} {u v : X → ℝ}

lemma pull [SigmaFinite μ] (h : Floats μ l s f u)
    {r} (hr : Measure.QuasiMeasurePreserving r ν μ) :
    Floats ν l s (fun i y => f i (r y)) (fun y => u (r y)) where
  start i := memLp_top_pull (h.start i) hr
  stop := memLp_top_pull h.stop hr
  test w hw := by
    obtain ⟨p,hp,hp'⟩ := transfer_test hr hw
    rw [hp' _ h.stop]
    exact (h.test _ hp).congr fun i => by rw [hp' _ (h.start i)]

lemma weight (h : Floats μ l s f u) (w) (hw : MemLp w ⊤ μ) :
    Floats μ l s (fun i x => w x * f i x) (fun x => w x * u x) where
  start i := hw.mul (h.start i)
  stop := hw.mul h.stop
  test p hp := by simpa only [mul_assoc] using h.test _ (int_mul_top hp hw)


lemma const_mul (h : Floats μ l s f u) (c : ℝ) :
    Floats μ l s (fun i x => c * f i x) (fun x => c * u x) :=
  h.weight _ (memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ => le_rfl))

lemma add (h : Floats μ l s f u) (h' : Floats μ l s g v) :
    Floats μ l s (fun i x => f i x + g i x) (fun x => u x + v x) where
  start i := (h.start i).add (h'.start i)
  stop := h.stop.add h'.stop
  test w hw := by
    simp only [mul_add]
    rw [integral_add (int_mul_top hw h.stop) (int_mul_top hw h'.stop)]
    exact ((h.test w hw).add (h'.test w hw)).congr fun i => by
      rw [integral_add (int_mul_top hw (h.start i)) (int_mul_top hw (h'.start i)), mul_add]

lemma sub (h : Floats μ l s f u) (h' : Floats μ l s g v) :
    Floats μ l s (fun i x => f i x - g i x) (fun x => u x - v x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.const_mul (-1))

lemma zero : Floats μ l s (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => MemLp.zero, MemLp.zero, fun _ _ => by simp; exact tendsto_const_nhds⟩

lemma sum {J : Type} (t : Finset J) {f : J → I → X → ℝ} {u : J → X → ℝ}
    (h : ∀ j ∈ t, Floats μ l s (f j) (u j)) :
    Floats μ l s (fun i x => ∑ j ∈ t, f j i x) (fun x => ∑ j ∈ t, u j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end Floats
end OAI.NumberTheory.Langlands.BlochKato

