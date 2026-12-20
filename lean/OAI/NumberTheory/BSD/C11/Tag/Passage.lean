module

public import OAI.NumberTheory.BSD.C11.Tag.Fourth
public import OAI.NumberTheory.BSD.C11.C.Lift.RawTagLaw
import OAI.NumberTheory.BSD.C11.Tag.Basic

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C11.RawTagLaw

variable {ι : Type*} {L : ι → Type*} [∀ i, Fintype (L i)]

/-- Finite raw tags, probability weights, T in a fixed finite set,
and specified measure on tags at each stage. -/
public structure WithLaw (p : ∀ i, L i → ℝ) (t : ∀ i, L i → Tag) (μ : ι → Measure Tag) : Prop where
  nonneg (i j) : 0 ≤ p i j
  mass (i) : ∑ j, p i j = 1
  T_fin : ∃ s : Set (Herm (Fin 2) ℝ), s.Finite ∧ ∀ i j, (t i j).T ∈ s
  law (i) : μ i = ∑ j, ENNReal.ofReal (p i j) • Measure.dirac (t i j)

variable {p : ∀ i, L i → ℝ} {t : ∀ i, L i → Tag}


section Law
variable {μ : ι → Measure Tag}

public lemma WithLaw.integrable {E : Type*} [NormedAddCommGroup E]
    (h : WithLaw p t μ) (i : ι) (f : Tag → E) :
    Integrable f (μ i) := by
  rw [h.law, integrable_finsetSum_measure]
  exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

public lemma WithLaw.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : WithLaw p t μ) (i : ι) (f : Tag → E) :
    ∫ x, f x ∂(μ i) = ∑ j, p i j • f (t i j) := by
  rw [h.law, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h.nonneg i j)]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

public lemma WithLaw.integral_real (h : WithLaw p t μ) (i : ι) (f : Tag → ℝ) :
    ∫ x, f x ∂(μ i) = ∑ j, p i j * f (t i j) :=
  h.integral i f

public lemma WithLaw.integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : WithLaw p t μ) (i : ι) {f : Tag → E} (hz : ∀ j, f (t i j) = 0) :
    ∫ x, f x ∂(μ i) = 0 := by
  simp [h.integral, hz]

end Law

open G

private lemma fourth_g (g : Plane) :
    ‖g‖ ^ 4 ≤ 4 * ∑ k : Fin 2 × Fin 2, (g k.1 k.2)^4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 2 × Fin 2 => 1)
    (fun k => (g k.1 k.2)^2)
  rw [show 4 = 2*2 from rfl, pow_mul, Herm.norm_sq, ← Fintype.sum_prod_type']
  simpa [Real.norm_eq_abs, ← pow_mul] using h

private lemma fourth_tag (t : Tag) {D : ℝ} (hd : ‖t.T‖ ^ 4 ≤ D) :
    ‖t‖ ^ 4 ≤ 4 * (∑ k : Fin 2 × Fin 2, (t.g k.1 k.2)^4) + D := by
  apply le_trans (b := ‖t.g‖ ^ 4 + ‖t.T‖ ^ 4) _ (add_le_add (fourth_g _) hd)
  rw [Prod.norm_def]
  rcases max_choice ‖t.1‖ ‖t.2‖ with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

variable {u : Filter ι} {a : ℝ}

public lemma fourthBound {μ : ι → Measure Tag} (h : RawTagLaw u a p t) (hw : WithLaw p t μ) :
    FourthBound μ := by
  choose C hC using h.fourth
  obtain ⟨s,fs,mem⟩ := hw.T_fin
  obtain ⟨D,hD⟩ := (fs.image (fun T => ‖T‖ ^ 4)).bddAbove
  refine ⟨4 * (∑ k : Fin 2 × Fin 2, C k.1 k.2) + D, fun i => ⟨hw.integrable .., ?_⟩⟩
  rw [hw.integral_real]
  have hd j : ‖(t i j).T‖ ^ 4 ≤ D := hD ⟨_,mem i j,rfl⟩
  calc
    _ ≤ ∑ j, (4 * ∑ k : Fin 2 × Fin 2, p i j * ((t i j).g k.1 k.2)^4) + ∑ j, p i j * D := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      apply (mul_le_mul_of_nonneg_left (fourth_tag _ (hd j)) (hw.nonneg i j)).trans
      rw [← Finset.mul_sum (a := p i j)]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul, hw.mass, one_mul, ← Finset.mul_sum, Finset.sum_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hC k.1 k.2 i)
        (by norm_num)) le_rfl

section Weak
variable {μ : ι → FiniteMeasure Tag} {ν : FiniteMeasure Tag}

/-- Any fixed finite set of T-values supporting all stages
also supports the limit. -/
public lemma WithLaw.limit_mem [u.NeBot] (hw : WithLaw p t (fun i => (μ i : Measure Tag)))
    (hμ : Tendsto μ u (𝓝 ν))
    {s : Set (Herm (Fin 2) ℝ)} (hs : s.Finite) (hm : ∀ i j, (t i j).T ∈ s) :
    ∀ᵐ x ∂(ν : Measure Tag), x.T ∈ s := by
  let g : Tag → ℝ := fun x => ∏ T ∈ hs.toFinset, dist x.T T
  have hc : Continuous g :=
    continuous_finsetProd _ fun _ _ => continuous_snd.dist continuous_const
  have hn x : 0 ≤ g x := Finset.prod_nonneg fun _ _ => dist_nonneg
  have he x : g x = 0 ↔ x.T ∈ s := by
    simp [g, Finset.prod_eq_zero_iff]
  obtain ⟨hi,hz⟩ := weak_bound hμ hc hn (Eventually.of_forall fun i =>
    ⟨hw.integrable i g, (hw.integral_zero i (fun j => (he _).mpr (hm i j))).le⟩)
  have z := hz.antisymm (integral_nonneg hn)
  exact ((integral_eq_zero_iff_of_nonneg hn hi).mp z).mono fun _ => (he _).mp

private lemma det_bound (x : Tag) : |x.T.det| ≤ 2 * (1 + ‖x‖ ^ 2) := by
  have hb : ‖x.T‖ ≤ ‖x‖ := (le_max_right ..).trans (Prod.norm_def x).ge
  have he i j : |x.T i j| ≤ ‖x‖ := (x.T.norm_apply_le ..).trans hb
  rw [Herm.det_eq, Matrix.det_fin_two]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul (he ..) (he ..) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (he ..) (he ..) (abs_nonneg _) (norm_nonneg _))).trans
  linarith

-- Performance: align the normed-to-seminormed instance path used by integrals.
local instance : SeminormedAddCommGroup Plane :=
  (inferInstance : NormedAddCommGroup Plane).toSeminormedAddCommGroup

local instance : NormedSpace ℝ Plane := inferInstance

public theorem tagLaw [u.NeBot] (h : RawTagLaw u a p t)
    (hw : WithLaw p t (fun i => (μ i : Measure Tag))) (hμ : Tendsto μ u (𝓝 ν)) :
    TagLaw a (ν : Measure Tag) id := by
  let G : Tag →L[ℝ] Plane := ContinuousLinearMap.fst ℝ _ _
  let T : Tag →L[ℝ] Plane := ContinuousLinearMap.snd ℝ _ _
  have b := h.fourthBound hw
  have m : MemLp id 2 (ν : Measure Tag) :=
    (b.memLp_limit hμ).mono_exponent (by norm_num)
  have iG : Integrable G ν := (G.comp_memLp' m).integrable (by norm_num)
  have iT : Integrable T ν := (T.comp_memLp' m).integrable (by norm_num)
  obtain ⟨s,hs,hm⟩ := hw.T_fin
  refine ⟨measurable_id, G.comp_memLp' m, ⟨s, hs, hw.limit_mem hμ hs hm⟩, ?_, ?_, ?_, ?_⟩
  · ext k l
    let e := TagLaw.entry k l
    change e (∫ x, G x ∂(ν : Measure Tag)) = 0
    rw [← e.integral_comp_comm iG]
    apply tendsto_nhds_unique (b.tendsto_linear hμ (e.comp G))
    refine tendsto_const_nhds.congr (fun i => ?_)
    have hz : ∫ x, G x ∂(μ i : Measure Tag) = 0 := (hw.integral i G).trans (h.mean_g i)
    simp only [ContinuousLinearMap.comp_apply,
      e.integral_comp_comm (hw.integrable i G), hz, map_zero]
  · ext k l
    let e := TagLaw.entry k l
    change e (∫ x, T x ∂(ν : Measure Tag)) = 0
    rw [← e.integral_comp_comm iT]
    apply tendsto_nhds_unique (b.tendsto_linear hμ (e.comp T))
    exact (h.mean_T k l).congr (fun i => (hw.integral_real i (e.comp T)).symm)
  · apply tendsto_nhds_unique (b.tendsto_integral hμ
      (Herm.continuous_det.comp continuous_snd) 2 det_bound)
    exact h.mean_det.congr (fun i => (hw.integral_real i (fun x => x.T.det)).symm)
  · intro x y
    apply tendsto_nhds_unique (b.tendsto_cross hμ
      ((TagLaw.quad x).comp G) ((TagLaw.quad y).comp T))
    exact (h.cross x y).congr (fun i =>
      (hw.integral_real i (fun z => z.g.quad x * z.T.quad y)).symm)

end Weak
end OAI.NumberTheory.BSD.C11.RawTagLaw
