module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-!
# Isolating a square-integrable representation

For an integrable diagonal coefficient satisfying Schur orthogonality, the conjugated
coefficient tests precisely for occurrence of the representation. We prove here the
key projection calculation for this.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Isolation

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] {τ : HilbRep G}

/-- If the conjugated test coefficient pairs nontrivially with a coefficient of τ,
then τ itself realizes the diagonal coefficient. -/
lemma diagonal (hu : τ.Unitary) {c : G → ℂ} (hc : Continuous c) (h1 : c 1 = 1)
    (hi : Integrable c μ) {d : ℂ}
    (he : ∀ a z, (∫ x, c x * conj (c (a⁻¹*x*z)) ∂μ) = d * c a * conj (c z))
    {v w : τ} (h : (∫ t, conj (c t) * ⟪w, τ.ρ t v⟫_ℂ ∂μ) ≠ 0) : c ∈ τ.diagonal := by
  let f t := conj (c t) • τ.ρ t v
  have hf : Integrable f μ := by
    apply (hi.norm.mul_const ‖v‖).mono'
      (hc.star.smul (τ.continuous_ρ v)).aestronglyMeasurable
    exact .of_forall fun x => by
      change ‖star (c x) • τ.ρ x v‖ ≤ _
      rw [norm_smul, norm_star, hu x v]
  let p := ∫ t, f t ∂μ
  have hp (y) : ⟪y, p⟫_ℂ = ∫ t, conj (c t) * ⟪y, τ.ρ t v⟫_ℂ ∂μ := by
    simp_rw [p, ← integral_inner hf, f, inner_smul_right]
  have pn : p ≠ 0 := by
    intro h0
    exact h (by rw [← hp, h0, inner_zero_right])
  have hp' (y) : ⟪p, y⟫_ℂ = ∫ t, c t * ⟪τ.ρ t v, y⟫_ℂ ∂μ := by
    rw [← inner_conj_symm, hp, ← integral_conj]
    simp only [map_mul, starRingEnd_self_apply, inner_conj_symm]
  let k (g) := ⟪v, τ.ρ g v⟫_ℂ
  have proj (a) : ⟪p, τ.ρ a p⟫_ℂ = d * c a * ⟪v, p⟫_ℂ := by
    have aux (x : G) :
        c x * ⟪τ.ρ x v, τ.ρ a p⟫_ℂ =
        ∫ z, k z * (c x * conj (c (a⁻¹ * (x*z)))) ∂μ := by
      rw [hu.inner_right, ← τ.ρ_mul, hp, ← integral_mul_left_eq_self _ (a⁻¹*x),
        ← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      beta_reduce
      rw [τ.ρ_mul (a⁻¹*x), hu.inner, mul_assoc (a⁻¹)]
      unfold k
      ring
    simp_rw [hp', aux]
    rw [integral_integral_swap]
    · rw [hp, ← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      simp_rw [integral_const_mul, ← mul_assoc (a⁻¹), he]
      unfold k
      ring
    · have hic : Integrable (fun g => conj (c g)) μ :=
        hi.mono (hc.star.aestronglyMeasurable) (.of_forall fun g => (norm_star (c g)).le)
      have h2 := hi.mul_prod (hic.comp_mul_left a⁻¹)
      have h3 := ((measurePreserving_prod_mul μ μ).integrable_comp h2.aestronglyMeasurable).mpr h2
      have hk : Continuous k := continuous_const.inner (τ.continuous_ρ v)
      exact h3.bdd_mul (hk.comp continuous_snd).aestronglyMeasurable
        (.of_forall fun z => (norm_inner_le_norm v (τ.ρ z.2 v)).trans_eq (by rw [hu _ _]))
  have pn2 : (‖p‖ : ℂ) ^ 2 = d * ⟪v, p⟫_ℂ := by
    simpa [h1, inner_self_eq_norm_sq_to_K] using proj 1
  refine ⟨(‖p‖ : ℂ)⁻¹ • p, ?_⟩
  funext a
  change ⟪_ • p, τ.ρ a (_ • p)⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right, proj, mul_right_comm d,
    ← pn2, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← pow_two, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (by simpa))]

open Set Filter Topology

lemma bump (μ : Measure G) [μ.IsHaarMeasure]
    {h : G → ℂ} (hh : Continuous h) (h1 : h 1 = 1) :
    ∃ g : G → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∫ t, h t * (∫ x, conj (g x) * g (x*t) ∂μ) ∂μ) ≠ 0 := by
  have hc : Continuous fun p : G × G => (h (p.1⁻¹ * p.2)).re := by fun_prop
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp
    ((hc.tendsto (1,1)) (lt_mem_nhds (a := 0) (by simp [h1])))
  obtain ⟨f,hf,h0,hk,hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G)))
    (isOpen_interior (s := u ∩ v)).isClosed_compl
    (by simpa using mem_interior_iff_mem_nhds.mpr (inter_mem hu hv))
  have hf1 : f 1 = 1 := hf rfl
  have hu' (x) (hx : f x ≠ 0) : x ∈ u ∩ v :=
    interior_subset (by_contra fun h => hx (h0 h))
  refine ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous,
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero, ?_⟩
  let F (p : G × G) := h p.1 * (f p.2 * (f (p.2*p.1) : ℂ))
  have hc : Continuous F := by unfold F; fun_prop
  have hi : Integrable F (μ.prod μ) := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact ((hk.prod hk).image
      (f := fun p => (p.1⁻¹ * p.2, p.1)) (by fun_prop))
    rintro ⟨t,x⟩ hx
    simp [F] at hx
    exact ⟨(x,x*t), ⟨subset_tsupport _ hx.2.1, subset_tsupport _ hx.2.2⟩, by simp⟩
  have pos : 0 < (∫ p, F p ∂(μ.prod μ)).re := by
    refine lt_of_lt_of_eq ?_ (integral_re hi)
    refine integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hc) hi.re
      (x := (1,1)) ?_ ?_
    · rintro ⟨t,x⟩
      change 0 ≤ (F _).re
      by_cases hx : f x = 0
      · simp [F,hx]
      by_cases hy : f (x*t) = 0
      · simp [F,hy]
      have : 0 < (h (x⁻¹*(x*t))).re :=
        huv (show (x,x*t) ∈ u ×ˢ v from ⟨(hu' _ hx).1, (hu' _ hy).2⟩)
      rw [inv_mul_cancel_left] at this
      simp [F]
      exact mul_nonneg this.le (mul_nonneg (hn x).1 (hn _).1)
    · simp [F,h1,hf1]
  have he : (∫ p, F p ∂(μ.prod μ)) ≠ 0 := by intro h; simp [h] at pos
  simpa only [integral_prod F hi, F, integral_const_mul, Complex.conj_ofReal] using he

end OAI.NumberTheory.Langlands.ArchGL.Isolation
