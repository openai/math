module

public import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Measurability for Eye

Phasewise solar distances are a.e. measurable for each fixed pair of
states. This implies a.e. measurability of all readings on strongly
measurable inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye.Law

open Langlands

open MeasureTheory Langlands.EN Langlands.Lab _root_.Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Geo finiteKit} {A : Lab finiteKit} {e : Eye X Ω} (h : e.Law μ)
include h

omit h in
private theorem ae_parameter {T : Type} [TopologicalSpace T] [Nonempty T]
    (g : Ω → T → ℝ) (hc : ∀ ω, Continuous (g ω))
    (hm : ∀ x, AEMeasurable (fun ω => g ω x) μ)
    {f : Ω → T} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun ω => g ω (f ω)) μ := by
  classical
  suffices ∀ p : Ω → T, StronglyMeasurable p → AEMeasurable (fun ω => g ω (p ω)) μ by
    obtain ⟨p,hp,a⟩ := hf
    apply (this p hp).congr
    filter_upwards [a] with ω hω using congrArg _ hω.symm
  intro p hp
  induction p, hp using StronglyMeasurable.induction' with
  | const => exact hm _
  | @pcw p q s _ _ hs ih jh =>
    obtain ⟨P,m,a⟩ := ih
    obtain ⟨Q,n,b⟩ := jh
    refine ⟨s.piecewise P Q, m.piecewise hs n, ?_⟩
    filter_upwards [a,b] with ω hω hω'
    simp only [Set.piecewise]
    split <;> assumption
  | lim _ _ ih hlim =>
    exact aemeasurable_of_tendsto_metrizable_ae atTop ih
      (Eventually.of_forall fun ω => ((hc ω).tendsto _).comp (hlim ω))

variable {x y : Ω → State X A}

theorem D_aemeasurable (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) :
    AEMeasurable (fun ω => (e.shade ω).D (x ω) (y ω)) μ := by
  refine ae_parameter (fun ω z => (e.shade ω).D z.1 z.2) ?_
    (fun z => h.meas_D ..) (hx.prodMk hy)
  intro ω
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have c : Continuous F.pt := by
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [F.dist_pt, NNReal.coe_one, one_mul] using (h.law ω).le (A := A)
  simp only [← F.dist_pt]
  exact (c.comp continuous_fst).dist (c.comp continuous_snd)

variable [IsCone X]

theorem δ_aemeasurable (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ)
    {s : Ω → ℝ} (hs : AEMeasurable s μ) :
    AEMeasurable (fun ω => e.δ (x ω) (y ω) (s ω) ω) μ := by
  simp only [h.δ_eq]
  apply h.D_aemeasurable
  · exact (continuous_fst.dilate continuous_snd).comp_aestronglyMeasurable
      (hs.aestronglyMeasurable.prodMk hx)
  · exact (continuous_fst.dilate continuous_snd).comp_aestronglyMeasurable
      (hs.aestronglyMeasurable.prodMk hy)

theorem j_aemeasurable (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) :
    AEMeasurable (fun ω => (e.shade ω).j (x ω) (y ω)) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae (atTop (α := ℝ)) ?_
    (Eventually.of_forall fun ω => (h.law ω).j_lim ..)
  intro n
  apply AEMeasurable.div_const
  apply AEMeasurable.sub <;> apply AEMeasurable.pow_const
  · exact (hx.dist aestronglyMeasurable_const).aemeasurable.const_mul _
  · exact h.D_aemeasurable ((continuous_const.dilate continuous_id).comp_aestronglyMeasurable hx) hy

theorem J_aemeasurable (hx : AEStronglyMeasurable x μ)
    {t : Ω → Tone A} (ht : AEMeasurable t μ) :
    AEMeasurable (fun ω => e.J (x ω) (t ω) ω) μ := by
  simp only [h.J_eq]
  apply h.j_aemeasurable hx
  obtain ⟨t',m,a⟩ := ht
  refine ⟨Tone.state X ∘ t', (Tone.stronglyMeasurable_state X).comp_measurable m, ?_⟩
  filter_upwards [a] with ω e using congrArg (Tone.state X) e

theorem basic : e.Basic μ where
  meas _ _ ht := h.J_aemeasurable aestronglyMeasurable_const ht
  zero_left := h.J_zero_left
  zero_right := h.J_zero_right
  lip x y := Eventually.of_forall fun ω t _ => h.J_lip x y t ω

end OAI.NumberTheory.Langlands.BlochKato.Eye.Law
