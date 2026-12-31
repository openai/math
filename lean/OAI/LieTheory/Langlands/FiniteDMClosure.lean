module

public import OAI.LieTheory.Langlands.FiniteDM
import OAI.LieTheory.Langlands.Radial.Dirac
import OAI.NumberTheory.Langlands.LieAlg.LieHaar

/-!
# Closure: finite-order factorization

Use `finiteDM.{u}` as an instance in closure files. Specify universe `u`
matching the Lie group.

Transport Dirac decomposition (proved by radial Taylor in `Radial/Dirac.lean`)
from exponential coordinates to Haar.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

universe u

open LieAlg Radial

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (m : ℕ) {s : Set G}

private def Transfer (μ : Measure G) (m : ℕ) (s : Set G) : Prop :=
  ∃ R > 0, ∀ k : LieAlg G → ℝ, Kernel m R k →
    ∃ K : G → ℂ, (IsC m K ∧ HasCompactSupport K ∧ tsupport K ⊆ s) ∧
      ∀ f : G → ℂ, Continuous f →
        (∫ X, k X • f (exp X)) = ∫ g, K g * f g ∂μ

private lemma transfer_left [μ.IsHaarMeasure] (hs : s ∈ 𝓝 1) : Transfer μ m s := by
  obtain ⟨U, D, hUo, hU, hD, hDp, hE, hμ, hlog⟩ := haar_exp μ
  have hnear : U ∩ exp ⁻¹' (s ∩ {g | IsCAt m log g}) ∈ 𝓝 0 := by
    refine inter_mem (hUo.mem_nhds hU) (continuous_exp.continuousAt ?_)
    rw [exp_zero]
    exact inter_mem hs (isCAt_log.eventually (by simp))
  obtain ⟨R, hRp, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨R, hRp, fun k hk => ?_⟩
  let w := fun X => ((k X / D X : ℝ) : ℂ)
  let K := (exp '' U).indicator (fun g => w (log g))
  have hKe {X} (hx : X ∈ U) : K (exp X) = w X := by
    simp [K, indicator_of_mem (mem_image_of_mem exp hx), hlog hx]
  let B := Metric.closedBall (0 : LieAlg G) R
  have hkB (X) (hx : X ∉ B) : k X = 0 := hk.supp X (by simpa [B] using hx)
  have hKB (g) (hg : g ∉ exp '' B) : K g = 0 := by
    by_cases h : g ∈ exp '' U
    · obtain ⟨X, hx, rfl⟩ := h
      rw [hKe hx]
      simp [w, hkB X (fun h => hg (mem_image_of_mem exp h))]
    exact indicator_of_notMem h _
  have hBc : IsCompact (exp '' B) := (isCompact_closedBall _ _).image continuous_exp
  have hKs : tsupport K ⊆ exp '' B :=
    closure_minimal (fun g hg => by_contra fun h => hg (hKB g h)) hBc.isClosed
  have hK : IsC m K := by
    rw [isC_iff_isCAt]
    intro g
    by_cases h : g ∈ exp '' B
    · obtain ⟨X, hx, rfl⟩ := h
      obtain ⟨hxU, -, hl⟩ := hR hx
      have hd : ContDiffAt ℝ m D X :=
        (hD.contDiffAt (hUo.mem_nhds hxU)).of_le le_top
      have hw : ContDiffAt ℝ m w (log (exp X)) := by
        rw [hlog hxU]
        exact Complex.ofRealCLM.contDiff.comp_contDiffAt X
          (hk.diff.contDiffAt.div hd (hDp X hxU).ne')
      change IsCAt m log (exp X) at hl
      refine (IsCAt.postcomp hl hw).congr_of_eventuallyEq ?_
      filter_upwards [hE.mem_nhds (mem_image_of_mem exp hxU)] with g hg
      exact indicator_of_mem hg _
    refine (isCAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hBc.isClosed.isOpen_compl.mem_nhds h] with g hg
    exact hKB g hg
  refine ⟨K, ⟨hK, hBc.of_isClosed_subset (isClosed_tsupport _) hKs, hKs.trans ?_⟩,
    fun f hf => ?_⟩
  · rintro g ⟨X, hx, rfl⟩
    exact (hR hx).2.1
  have h1 : ∀ X ∉ U, k X • f (exp X) = 0 := by
    intro X hx
    rw [hkB X (fun h => hx (hR h).1), zero_smul]
  have h2 : ∀ g ∉ exp '' U, K g * f g = 0 :=
    fun g hg => by simp [K, hg]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h2, hμ,
    integral_map continuous_exp.measurable.aemeasurable
      (show Continuous (fun g => K g * f g) from hK.continuous.mul hf).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (hD.continuousOn.aemeasurable hUo.measurableSet).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hUo.measurableSet fun X hx => ?_
  rw [ENNReal.toReal_ofReal (hDp X hx).le, hKe hx]
  unfold w
  rw [← Complex.real_smul]
  rw [smul_smul, mul_div_cancel₀ _ (hDp X hx).ne']

private lemma transfer_right [μ.inv.IsHaarMeasure] (hs : s ∈ 𝓝 1) : Transfer μ m s := by
  have hs' : {g : G | g⁻¹ ∈ s} ∈ 𝓝 1 := continuous_inv.continuousAt (by simpa)
  obtain ⟨R, hR, h⟩ := transfer_left μ.inv m hs'
  refine ⟨R, hR, fun k hk => ?_⟩
  have hk' : Kernel m R (fun X => k (-X)) :=
    ⟨hk.diff.comp contDiff_id.neg, fun X hx => hk.supp _ (by simpa)⟩
  obtain ⟨K, ⟨hK, hKc, hKs⟩, he⟩ := h _ hk'
  have hKs' : tsupport (fun g : G => K g⁻¹) ⊆ {g | g⁻¹ ∈ tsupport K} :=
    closure_minimal (fun _ hg => subset_tsupport K hg)
      ((isClosed_tsupport _).preimage continuous_inv)
  refine ⟨_, ⟨hK.comp_inv, hKc.comp_homeomorph (Homeomorph.inv G), hKs'.trans ?_⟩,
    fun f hf => ?_⟩
  · intro g hg
    simpa using (show g⁻¹⁻¹ ∈ s from hKs hg)
  rw [← integral_neg_eq_self]
  have hinv : MeasurableEmbedding (Inv.inv : G → G) :=
    (MeasurableEquiv.inv G).measurableEmbedding
  simpa only [Function.comp_apply, exp_neg, Measure.inv,
    hinv.integral_map, inv_inv]
    using he _ (hf.comp continuous_inv)

omit [BorelSpace G] in
private lemma of_transfer (h : Transfer μ m s) :
    ∃ (r : ℕ) (k : Fin r → G → ℂ) (xs : Fin r → List (LieAlg G)),
      (∀ i, IsC m (k i) ∧ HasCompactSupport (k i) ∧ tsupport (k i) ⊆ s) ∧
      ∀ f : G → ℂ, Smooth f →
        f 1 = ∑ i, ∫ g, k i g * leftItr (xs i) f g ∂μ := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨r, k, xs, hk, he⟩ := decomp (G := G) volume m hR
  choose K hK hKe using fun i => h _ (hk i)
  refine ⟨r, K, xs, hK, fun f hf => ?_⟩
  rw [he f hf]
  exact Finset.sum_congr rfl fun i _ => hKe i _ (hf.smooth_leftItr _).continuous

public theorem finiteDM : FiniteDM.{u} where
  expand μ _ m _ hs := of_transfer μ m (transfer_left μ m hs)
  expand_right μ _ m _ hs := of_transfer μ m (transfer_right μ m hs)

end OAI.LieTheory.Langlands
