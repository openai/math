module
public import OAI.Analysis.Fredholm.LocalIndex
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Fredholm via compactness

Peetre's lemma, parametrices modulo compacts and stability under compact perturbation.
-/

noncomputable section
public section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap

open Module Function

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {M : F →L[ℝ] G} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

open Filter Topology Metric

/-- Sequential criterion for closed range and finite kernel on Banach spaces. -/
@[expose] def Peetre (L : E →L[ℝ] F) : Prop :=
  ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
    ∀ y : F, Tendsto (fun n => L (x n)) atTop (𝓝 y) →
      ∃ (a : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

theorem Peetre.finiteDimensional_ker (h : Peetre L) : FiniteDimensional ℝ L.ker := by
  apply FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (c := (0 : L.ker))
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  let s n := (x n).val
  have hs n : ‖s n‖ ≤ 1 := by
    change ‖x n‖ ≤ 1
    simpa [Metric.mem_closedBall] using hx n
  have ht : Tendsto (fun n => L (s n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (show L (s n) = 0 from (x n).property).symm)
  obtain ⟨a, φ, hφ, ha⟩ := h s hs 0 ht
  have hker : a ∈ L.ker :=
    L.isClosed_ker.mem_of_tendsto ha (Eventually.of_forall fun n => (x (φ n)).property)
  have t : Tendsto (x ∘ φ) atTop (𝓝 ⟨a, hker⟩) :=
    tendsto_subtype_rng.mpr ha
  exact ⟨_, isClosed_closedBall.mem_of_tendsto t (Eventually.of_forall fun n => hx (φ n)), φ, hφ, t⟩

theorem Peetre.isClosed_range (h : Peetre L) : IsClosed (L.range : Set F) := by
  obtain ⟨R, hR⟩ := exists_ker_retraction h.finiteDimensional_ker
  apply IsSeqClosed.isClosed
  intro y b hy hb
  have lift n : ∃ x, L x = y n ∧ R x = 0 := by
    obtain ⟨x, hx⟩ := hy n
    exact ⟨x - (R x).val, by rw [map_sub, show L (R x) = 0 from (R x).property, sub_zero]; exact hx,
      by rw [map_sub, hR, sub_self]⟩
  choose x hx hRx using lift
  let t n := (1 + ‖x n‖)⁻¹
  have ht n : 0 < t n := by unfold t; positivity
  let z n := t n • x n
  have normed n : t n + ‖z n‖ = 1 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (ht n).le, ← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨r, _, φ, hφ, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    (x := t) (fun n => ⟨(ht n).le, by rw [← normed n]; exact le_add_of_nonneg_right (norm_nonneg _)⟩)
  have hz : Tendsto (fun n => L (z (φ n))) atTop (𝓝 (r • b)) :=
    (hr.smul (hb.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => by simp [z, hx])
  obtain ⟨a, ψ, hψ, ha⟩ := h (z ∘ φ)
    (fun n => by rw [← normed (φ n)]; exact le_add_of_nonneg_left (ht _).le) _ hz
  have e : L a = r • b :=
    tendsto_nhds_unique ((L.continuous.tendsto _).comp ha) (hz.comp hψ.tendsto_atTop)
  have hr0 : r ≠ 0 := by
    intro h0
    have kn : a ∈ L.ker := show L a = 0 by rw [e, h0, zero_smul]
    have ra : R a = 0 := tendsto_nhds_unique ((R.continuous.tendsto _).comp ha)
      (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => by simp [z, hRx])
    have a0 : a = 0 := congrArg Subtype.val ((hR ⟨a, kn⟩).symm.trans ra)
    have : r + ‖a‖ = 1 := tendsto_nhds_unique ((hr.comp hψ.tendsto_atTop).add ha.norm)
      (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => (normed _).symm)
    simp [a0, h0] at this
  exact ⟨r⁻¹ • a, show L (r⁻¹ • a) = _ by rw [map_smul, e, inv_smul_smul₀ hr0]⟩

private theorem compact_subsequence (K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => K (x (φ n))) atTop (𝓝 y) := by
  obtain ⟨S, hS, hs⟩ := IsCompactOperator.image_closedBall_subset_compact (f := K.toLinearMap) hK 1
  obtain ⟨y, _, φ, hφ, hy⟩ := hS.tendsto_subseq (x := fun n => K (x n))
    (fun n => hs ⟨_, by simpa using hx n, rfl⟩)
  exact ⟨_, _, hφ, hy⟩

theorem peetre_of_estimate [CompleteSpace E] (K : E →L[ℝ] G) (hK : IsCompactOperator K)
    (C : ℝ) (h : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖K x‖)) : Peetre L := by
  intro x hx y hy
  obtain ⟨z, φ, hφ, hz⟩ := compact_subsequence K hK x hx
  have hc : CauchySeq (x ∘ φ) := by
    have a := cauchySeq_iff_tendsto_dist_atTop_0.mp (hy.comp hφ.tendsto_atTop).cauchySeq
    have b := cauchySeq_iff_tendsto_dist_atTop_0.mp hz.cauchySeq
    have c := (a.add b).const_mul C
    rw [add_zero, mul_zero] at c
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ c
    rintro ⟨m, n⟩
    simpa only [Function.comp_apply, dist_eq_norm, map_sub] using h (x (φ m) - x (φ n))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, φ, hφ, ha⟩

/-- One-sided parametrix. -/
theorem peetre_of_parametrix (R : F →L[ℝ] E)
    (h : IsCompactOperator (R.comp L - .id ℝ E : E →L[ℝ] E)) :
    Peetre L := by
  intro x hx y hy
  obtain ⟨z, φ, hφ, hz⟩ := compact_subsequence _ h x hx
  refine ⟨R y - z, φ, hφ, ?_⟩
  apply (((R.continuous.tendsto _).comp (hy.comp hφ.tendsto_atTop)).sub hz).congr'
  exact Eventually.of_forall fun n => sub_sub_cancel _ _

theorem finiteDimensional_cok_of_parametrix_closed (R : F →L[ℝ] E)
    (h : IsCompactOperator (L.comp R - .id ℝ F : F →L[ℝ] F))
    (hc : IsClosed (L.range : Set F)) :
    FiniteDimensional ℝ (F ⧸ L.range) := by
  have hk : IsCompactOperator (L.range.mkQ) := by
    have hu : (-(L.range.mkQL ∘ (L.comp R - .id ℝ F : F →L[ℝ] F))) = L.range.mkQ := by
      funext y
      change -(L.range.mkQ (L (R y) - y)) = L.range.mkQ y
      have : L.range.mkQ (L (R y)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
      rw [map_sub, this, zero_sub, neg_neg]
    exact hu ▸ (h.clm_comp L.range.mkQL).neg
  obtain ⟨V, hV, S, hS, hs⟩ := (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mp hk
  have nh := L.range.isOpenQuotientMap_mkQ.isOpenMap.image_mem_nhds hV
  rw [map_zero] at nh
  have : LocallyCompactSpace (F ⧸ L.range) :=
    isCompactOperator_id_iff_locallyCompactSpace.mp
      ((isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
        ⟨_, nh, S, hS, by simpa using hs⟩)
  exact FiniteDimensional.of_locallyCompactSpace ℝ

theorem isFredholm_of_parametrices (R S : F →L[ℝ] E)
    (hR : IsCompactOperator (L.comp R - .id ℝ F : F →L[ℝ] F))
    (hS : IsCompactOperator (S.comp L - .id ℝ E : E →L[ℝ] E)) :
    L.IsFredholm :=
  let h := peetre_of_parametrix S hS
  ⟨h.finiteDimensional_ker, finiteDimensional_cok_of_parametrix_closed R hR h.isClosed_range⟩

theorem isFredholm_of_parametrix (R : F →L[ℝ] E)
    (hr : IsCompactOperator (L.comp R - .id ℝ F : F →L[ℝ] F))
    (hl : IsCompactOperator (R.comp L - .id ℝ E : E →L[ℝ] E)) :
    L.IsFredholm := isFredholm_of_parametrices R R hr hl

theorem finiteDimensional_cok_of_parametrix (R : F →L[ℝ] E)
    (h : IsCompactOperator (L.comp R - .id ℝ F : F →L[ℝ] F)) :
    FiniteDimensional ℝ (F ⧸ L.range) :=
  finiteDimensional_cok_left_of_comp (isFredholm_of_parametrix (L := L.comp R) (.id ..) h h).cok_finiteDimensional

theorem compact_of_finiteDimensional_range (h : FiniteDimensional ℝ L.range) :
    IsCompactOperator L := by
  exact (isCompactOperator_of_locallyCompactSpace_dom L.rangeRestrict).clm_comp L.range.subtypeL

variable [CompleteSpace E] [CompleteSpace F]

theorem IsFredholm.compact_parametrix (h : L.IsFredholm) :
    ∃ R : F →L[ℝ] E,
      IsCompactOperator (L.comp R - .id ℝ F : F →L[ℝ] F) ∧
      IsCompactOperator (R.comp L - .id ℝ E : E →L[ℝ] E) := by
  obtain ⟨R, h₁, h₂⟩ := h.parametrix
  exact ⟨R, compact_of_finiteDimensional_range h₁, compact_of_finiteDimensional_range h₂⟩

theorem IsFredholm.peetre (h : L.IsFredholm) : Peetre L := by
  obtain ⟨R, _, hr⟩ := h.compact_parametrix
  exact peetre_of_parametrix R hr

theorem IsFredholm.add_compact (h : L.IsFredholm) {K : E →L[ℝ] F}
    (hk : IsCompactOperator K) : (L + K).IsFredholm := by
  obtain ⟨R, h₁, h₂⟩ := h.compact_parametrix
  apply isFredholm_of_parametrix R
  · rw [add_comp, add_sub_right_comm]
    exact h₁.add (hk.comp_clm R)
  · rw [comp_add, add_sub_right_comm]
    exact h₂.add (hk.clm_comp R)

theorem IsFredholm.index_add_compact (h : L.IsFredholm) {K : E →L[ℝ] F}
    (hk : IsCompactOperator K) : (L + K).index = L.index := by
  have hc : Continuous (fun t : ℝ => L + t • K) := by fun_prop
  simpa using index_constant hc (fun t => h.add_compact (hk.smul t)) 1 0

theorem IsFredholm.of_compact_sub (h : L.IsFredholm) {K : E →L[ℝ] F}
    (hk : IsCompactOperator (K - L : E →L[ℝ] F)) : K.IsFredholm := by
  simpa only [add_sub_cancel] using h.add_compact hk

theorem IsFredholm.index_eq_of_compact_sub (h : L.IsFredholm) {K : E →L[ℝ] F}
    (hk : IsCompactOperator (K - L : E →L[ℝ] F)) : K.index = L.index := by
  simpa only [add_sub_cancel] using h.index_add_compact hk

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (Peetre peetre_of_estimate peetre_of_parametrix finiteDimensional_cok_of_parametrix_closed
    isFredholm_of_parametrices isFredholm_of_parametrix finiteDimensional_cok_of_parametrix compact_of_finiteDimensional_range)

end ContinuousLinearMap

namespace ContinuousLinearMap.Peetre

export OAI.Analysis.Fredholm.Peetre
  (finiteDimensional_ker isClosed_range)

end ContinuousLinearMap.Peetre

namespace ContinuousLinearMap.IsFredholm

export OAI.Analysis.Fredholm.IsFredholm
  (compact_parametrix peetre add_compact index_add_compact of_compact_sub index_eq_of_compact_sub)

end ContinuousLinearMap.IsFredholm
