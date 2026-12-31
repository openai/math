module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer
public import OAI.NumberTheory.Langlands.UFrame.Spot
import OAI.Analysis.Langlands.Age.Profile
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.UFrame.SpotMean

/-!
# Canonical pane

Take all spots of the tail filter where f has positive limit.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Layer

open Analysis.Langlands

open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {D : Deck}
  (L : Layer R D) {f : Age R.G}

@[expose] def allPane (hf : R.Tile f)
    (proj : ∀ i, MeasurePreserving (L.s i).label (L.s i).μ (TimeGroup.kappa R.G)) : L.Pane f where
  sees p := p.U.f ≤ L.U.tail (fun i => (L.s i).μ)
  detect g C hg test := by
    let K := tsupport (⇑f)
    have hc : IsCompact K := hf.compact.hasCompactSupport
    let μ i := (L.s i).μ.restrict ((L.s i).label ⁻¹' K)
    have hm : L.U.Thick μ := by
      refine ⟨(TimeGroup.kappa R.G K).toNNReal, .of_forall fun i => ?_⟩
      rw [ENNReal.coe_toNNReal hc.measure_lt_top.ne]
      unfold μ
      rw [Measure.restrict_apply_univ, (proj i).measure_preimage hc.measurableSet.nullMeasurableSet]
    have ht : L.U.Tame μ g := by
      obtain ⟨B,hB⟩ := hf.compact.hasCompactSupport.exists_bound_of_continuous hf.continuous
      refine .of_bound (hg.mono fun i h => h.1.1.restrict) (|C| * B) ?_
      exact hg.mono fun _ h => ae_restrict_of_ae (h.2.mono fun _ e => e.trans
        (mul_le_mul (le_abs_self _) ((le_abs_self _).trans (hB _)) (hf.nonneg _) (abs_nonneg _)))
    suffices ∀ w : L.U.Spot μ, 0 ≤ w.eval g by
      refine ((Lower.of_tendsto (ht.tendsto_mean hm)).weak (ht.mean_nonneg hm this)).congr
        (hg.mono fun i hi => setIntegral_eq_integral_of_ae_compl_eq_zero (hi.2.mono fun x e h => ?_))
      rwa [image_eq_zero_of_notMem_tsupport h, mul_zero, abs_nonpos_iff] at e
    intro w
    let l (z : Σ i, (L.s i).Ω) := (L.s z.1).label z.2
    have hw : ∀ᶠ z in w.f, l z ∈ K :=
      w.of_ae (.of_forall fun i => ae_restrict_mem ((proj i).measurable hc.measurableSet))
    obtain ⟨z,-,hz⟩ := hc.ultrafilter_le_nhds' (w.1.map l) hw
    change Tendsto l w.f (𝓝 z) at hz
    rcases (show 0 ≤ f z from hf.nonneg z).eq_or_lt with e | e
    · have a : |w.eval g| ≤ C * f z :=
        le_of_tendsto_of_tendsto (ht.tendsto w).abs
          (tendsto_const_nhds.mul ((hf.continuous.tendsto z).comp hz))
          (w.of_ae (hg.mono fun _ h => ae_restrict_of_ae h.2))
      rw [← e, mul_zero, abs_nonpos_iff] at a
      exact a.ge
    have le : w.f ≤ L.U.tail (fun i => (L.s i).μ) :=
      w.le_tail.trans fun _ h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => zero_le) (fun _ => Measure.restrict_le_self _)
    let p : L.Spot f := ⟨w.u, z, e, hz, fun _ h => le (UFrame.eventually_tail_of_ae h)⟩
    exact (test p le).le (ht.tendsto w) (Eventually.of_forall fun _ => le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.SR.Layer
