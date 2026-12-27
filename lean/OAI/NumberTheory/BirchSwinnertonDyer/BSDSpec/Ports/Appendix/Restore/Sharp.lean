module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Moments
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Sharpness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3 BSD.P4.Spec
open MeasureTheory Filter Metric Set Real Asymptotics
open Bornology Potential.Normalized
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix.Restore
open Disk

variable {W : ℂ → ℝ} {μ : Mass} {K : Set ℂ} {z : ℂ} {θ q : ℝ}

private theorem pieces {ν : Measure ℂ} [NullSingletonClass ν] (h : ν ≠ 0) (n : ℕ) :
    ∃ B : Fin n → Set ℂ, (∀ i, IsCompact (B i)) ∧ (∀ i, 0 < ν (B i)) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  have hi : ν.support.Infinite := by
    intro he
    have := ae_neBot.mpr h
    obtain ⟨_,ha,hb⟩ := (Eventually.and Measure.support_mem_ae
      (he.countable.ae_notMem ν)).exists
    exact hb ha
  let x (i : Fin n) := hi.natEmbedding _ i.val
  have hx : Function.Injective (fun i => (x i).val) :=
    Subtype.val_injective.comp ((hi.natEmbedding _).injective.comp Fin.val_injective)
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → δ + δ < dist (x i).val (x j).val := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun he => ?_
    have hp : (0:ℝ) < dist (x i).val (x j).val := dist_pos.mpr (hx.ne he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hp))] with δ hδ
    exact (lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hδ |>.trans_eq' (two_mul δ)
  obtain ⟨δ,hδ,hp⟩ := (hd.and self_mem_nhdsWithin).exists
  exact ⟨_,fun _ => isCompact_closedBall _ δ,
    fun i => (Measure.mem_support_iff_forall _).mp (x i).property _ (closedBall_mem_nhds _ hp),
    fun _ _ he => closedBall_disjoint_closedBall (hδ _ _ he)⟩

variable {ι : Type} [Fintype ι] (ν : Measure ℂ) (B : ι → Set ℂ) (c : ι → ℝ)

def tint : Measure ℂ :=
  ∑ i, (c i).toNNReal • ν.restrict (B i)

theorem tint_mem (hs : ∀ᵐ x ∂ν, x ∈ K) :
    ∀ᵐ x ∂tint ν B c, x ∈ K := by
  rw [ae_iff, tint, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply, show ν.restrict (B i) {x | x ∉ K} = 0 from ae_restrict_of_ae hs,
      smul_zero]

theorem tint_piece (hc : ∀ i, IsCompact (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι) :
    (tint ν B c).real (B i) = max (c i) 0 * ν.real (B i) := by
  classical
  rw [tint, measureReal_def, Measure.finsetSum_apply, Finset.sum_eq_single_of_mem i (by simp)]
  · rw [Measure.smul_apply, Measure.restrict_apply (hc i).measurableSet, inter_self]
    simp [measureReal_def]
  · intro j _ he
    rw [Measure.smul_apply, Measure.restrict_apply (hc i).measurableSet,
        (hd he).symm.inter_eq, measure_empty, smul_zero]

variable [IsFiniteMeasure ν]

instance : IsFiniteMeasure (tint ν B c) := by unfold tint; infer_instance

def blend : Mass :=
  ⟨tint ν B c, tint ν B (-c), fun _ _ => ⟨measure_lt_top .., measure_lt_top ..⟩⟩

theorem blend_piece (hc : ∀ i, IsCompact (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι) :
    (blend ν B c).val (B i) = c i * ν.real (B i) := by
  simp only [Mass.val, blend, tint_piece ν B _ hc hd, Pi.neg_apply, ← sub_mul,
    max_zero_sub_eq_self]

theorem blend_supported (hs : ∀ᵐ x ∂ν, x ∈ K) : Supported (blend ν B c) K :=
  (Measure.restrict_eq_zero.mpr (tint_mem ν B c hs)).trans
    (Measure.restrict_eq_zero.mpr (tint_mem ν B (-c) hs)).symm

theorem blend_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hs : ∀ᵐ x ∂ν, x ∈ K) {f : ℂ → G} (hi : Integrable f ν) :
    (∫ x in K, f x ∂(blend ν B c).pos) - (∫ x in K, f x ∂(blend ν B c).neg) =
      ∑ i, c i • (∫ x in B i, f x ∂ν) := by
  have hh (d : ι → ℝ) :
      (∫ x in K, f x ∂(tint ν B d)) = ∑ i, max (d i) 0 • (∫ x in B i, f x ∂ν) := by
    rw [Measure.restrict_eq_self_of_ae_mem (tint_mem ν B d hs), tint,
        integral_finsetSum_measure (fun _ _ => hi.restrict.smul_measure_nnreal)]
    simp_rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal']
  simp only [blend, hh, ← Finset.sum_sub_distrib, Pi.neg_apply, ← sub_smul, max_zero_sub_eq_self]

theorem blend_cont (h : Cool ν) (hK : IsCompact K) (hs : ∀ᵐ x ∂ν, x ∈ K) :
    Continuous (V (blend ν B c) K) := by
  have he := funext fun z => blend_eq ν B c hs (log_int hK hs (h.hot z))
  rw [show V (blend ν B c) K = _ from he]
  refine continuous_finsetSum _ fun i _ => Continuous.const_smul ?_ (c i)
  exact (h.mono Measure.restrict_le_self).continuous hK (ae_restrict_of_ae hs)

theorem sharp_example (E) (h : ¬Polar E) (m : ℕ) :
    ∃ K W μ, IsCompact K ∧ K ⊆ E ∧
    Curvature W μ ∧ Tests μ K ∧ (∃ S, IsCompact S ∧ μ.val S ≠ 0) ∧
    Continuous W ∧ Normalized W ∧ (∀ j ≤ m, moment μ K j = 0) ∧
    W =O[cobounded ℂ] fun z => (‖z‖ ^ (m+1))⁻¹ := by
  obtain ⟨K,hs,hK,ρ,hf,hp,hmem,hcool⟩ := nonpolar h
  have := hcool.atomless
  let n := Module.finrank ℝ (Fin (m+1) → ℂ)
  obtain ⟨B,hB,hpos,hd⟩ := pieces hp (n+1)
  let v i (j : Fin (m+1)) := ∫ x in B i, x^j.val ∂ρ
  have hn : ¬LinearIndependent ℝ v := by
    intro hi
    simpa [n] using hi.fintype_card_le_finrank
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hm j (hj : j ≤ m) : moment (blend ρ B c) K j = 0 := by
    rw [moment, blend_eq ρ B c hmem]
    · simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        using congrFun hc ⟨j, Nat.lt_succ_of_le hj⟩
    · rw [← Measure.restrict_eq_self_of_ae_mem hmem]
      exact (continuousOn_id.pow j).integrableOn_compact hK
  have ht := blend_supported ρ B c hmem
  have hw := ht.curvature_V hK
  have hli := hw.locallyIntegrable
  have he := error hK hm
  refine ⟨_,_,_,hK,hs,hw,ht.tests,⟨_,hB i,?_⟩,blend_cont _ _ _ hcool hK hmem,?_,hm,he⟩
  · rw [blend_piece ρ B c hB hd]
    exact mul_ne_zero hi (ENNReal.toReal_pos (hpos i).ne' (measure_ne_top _ _)).ne'
  · refine ⟨hli, ⟨3,(slow hli (small hK _)).isBigO⟩, 1/2, by norm_num, decay_zero.mp ?_⟩
    exact from_exterior he (by positivity) (by constructor <;> norm_num)

end BSDSpec.Ports.Appendix.Restore

end OAI.NumberTheory.BirchSwinnertonDyer
