module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol

/-!
Consequences of the extension theorem.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open Function.Periodic
open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}


lemma high_decay {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] {f : ℂ → D}
    (hf : AnalyticAt ℂ f 0) {e : ℕ} (he : 0 < e) :
    ∀ᶠ z in high, ‖f (qParam e z) - f 0‖ ≤ Real.exp (-(π/e) * z.im) / 2 := by
  obtain ⟨c,hc⟩ := hf.differentiableAt.isBigO_sub.bound
  have ht := Real.tendsto_exp_atTop.comp (high_im.const_mul_atTop (show 0 < π / e by positivity))
  filter_upwards [(high_qParam he).eventually hc, ht.eventually (eventually_ge_atTop (2*c))]
    with z hz hc
  refine hz.trans ?_
  rw [sub_zero, norm_qParam, le_div_iff₀ (by norm_num)]
  calc
    _ = (2*c) * Real.exp (-2 * π * z.im / e) := by ring
    _ ≤ Real.exp (π/e * z.im) * Real.exp (-2 * π * z.im / e) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Quantitative extension as a near-identity transport before twisting. -/
theorem Cusp.transport (h : Cusp w B M F) :
    ∃ (δ : ℝ) (E : ℂ → Matrix ι ι ℂ), 0 < δ ∧ Tendsto E high (𝓝 1) ∧
    ∀ᶠ z in high, IsUnit (E z) ∧ ‖E z - 1‖ + ‖(E z)⁻¹ - 1‖ ≤ Real.exp (-δ * z.im) ∧
      F z = pushFil (twist M z * E z) (limitFil w M F) := by
  obtain ⟨e,he⟩ := h.quasi
  obtain ⟨g,hg⟩ := h.arcFrames he
  let f (t : ℂ) := g t * (g 0)⁻¹
  have hu := hg.limit.isUnit
  have hf : AnalyticAt ℂ f 0 := hg.analytic.mul analyticAt_const
  have h0 : f 0 = 1 := mat_mul_inv hu
  have hpos := he.pos
  refine ⟨π/e, f ∘ qParam e, by positivity, h0 ▸ hf.continuousAt.tendsto.comp (high_qParam hpos), ?_⟩
  have hi := analytic_mat_inv hf (h0 ▸ isUnit_one)
  filter_upwards [hg.event, high_decay hf hpos, high_decay hi hpos] with z hz h1 h2
  simp only [Function.comp_apply]
  rw [h0] at h1
  simp only [h0, inv_one] at h2
  refine ⟨hz.unpush.isUnit.mul (mat_inv_unit hu), (add_le_add h1 h2).trans ?_, ?_⟩
  · rw [add_halves]
  · rw [hz.flag, hg.limit.flag, pushFil_colFil]
    simp [f, mul_assoc, mat_inv_mul hu]

/-- Quantitative version as a near-identity transport before twisting.
The rate depends on monodromy. -/
theorem Cusp.approx_limit (h : Cusp w B M F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in high, ∃ E : Matrix ι ι ℂ,
      IsUnit E ∧ ‖E - 1‖ + ‖E⁻¹ - 1‖ ≤ Real.exp (-δ * z.im) ∧
      F z = pushFil (twist M z * E) (limitFil w M F) := by
  obtain ⟨δ,E,hδ,_,hE⟩ := h.transport
  exact ⟨δ,hδ,hE.mono fun z hz => ⟨E z,hz⟩⟩

lemma Cusp.invariant_bilinear (h : Cusp w B M F) : Mᵀ * B * M = B := by
  have : Mᵀ = Mᴴ := by
    obtain ⟨m,rfl⟩ := h.integral
    ext; simp [extendMat]
  rw [this]
  exact h.invariant

lemma Cusp.unit_B (h : Cusp w B M F) : IsUnit B := by
  have := high_neBot
  obtain ⟨_, hz⟩ := h.regular.exists
  exact hz.polar.isUnit

lemma SelfDual.pull {G : Fil ι} {A : Matrix ι ι ℂ}
    (h : SelfDual B (pushFil A G)) (hu : IsUnit A) :
    SelfDual (Aᵀ * B * A) G := by
  intro p x
  have e (y : ι → ℂ) :
      x ⬝ᵥ (Aᵀ * B * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ B *ᵥ A *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have k := h p (A *ᵥ x)
  rw [mem_pushFil_iff hu, mat_inv_mulVec hu] at k
  rw [k]
  simp only [mem_pushFil, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e]

lemma selfDual_of_tendsto {G : Fil ι} {X : Type*} {l : Filter X} [l.NeBot]
    {A : X → Matrix ι ι ℂ} (hu : IsUnit B) (h : Tendsto A l (𝓝 B))
    (hd : ∀ᶠ t in l, SelfDual (A t) G) :
    SelfDual B G := by
  intro p x
  constructor
  · intro hx y hy
    have hc : Continuous (fun C : Matrix ι ι ℂ => x ⬝ᵥ C *ᵥ y) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto B).comp h) tendsto_const_nhds
      (hd.mono fun t ht => (ht p x).mp hx y hy)
  · intro hx
    have h' : Tendsto (fun t => B * (A t)⁻¹) l (𝓝 1) := by
      rw [← mat_mul_inv hu]
      exact tendsto_const_nhds.mul (tendsto_mat_inv h hu)
    have hc : Continuous (fun C : Matrix ι ι ℂ => Cᵀ *ᵥ x) :=
      continuous_id.matrix_transpose.matrix_mulVec continuous_const
    have tx := (hc.tendsto 1).comp h'
    rw [transpose_one, one_mulVec] at tx
    apply (G p).closed_of_finiteDimensional.mem_of_tendsto tx
    filter_upwards [hd, h.eventually (Units.isOpen.eventually_mem hu)] with t ht ht'
    apply (ht p _).mpr
    intro y hy
    rw [Function.comp_apply, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
        mul_assoc, mat_inv_mul ht', mul_one]
    exact hx y hy

/-- The exact bilinear orthogonality of an opposed system persists. -/
theorem Cusp.selfDual_limit (h : Cusp w B M F)
    (ho : ∀ᶠ z in high, Opposed w B (F z)) :
    SelfDual B (limitFil w M F) := by
  obtain ⟨_,E,_,hE,hevent⟩ := h.transport
  have := high_neBot
  have hc : Continuous (fun C : Matrix ι ι ℂ => Cᵀ * B * C) :=
    (continuous_id.matrix_transpose.mul continuous_const).mul continuous_id
  have tt : Tendsto (fun z => (E z)ᵀ * B * E z) high (𝓝 B) := by
    simpa [Function.comp_def] using (hc.tendsto 1).comp hE
  apply selfDual_of_tendsto h.unit_B tt
  filter_upwards [hevent, ho] with z he ho'
  rw [he.2.2] at ho'
  have hh := ho'.selfDual.pull ((h.quasi.twist_unit z).mul he.1)
  have hp := h.quasi.pairing h.invariant_bilinear z
  rw [← hp]
  simpa [transpose_mul, mul_assoc] using hh

lemma IsPoly.sector_growth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : ℂ → D} (hf : IsPoly f) (a : ℝ) :
    ∃ N : ℕ, ∀ᶠ z in sector a, ‖f z‖ ≤ z.im ^ N := by
  obtain ⟨c,n,_,hb⟩ := hf.bound
  let b := max 1 (a + 1)
  refine ⟨n+1, ?_⟩
  filter_upwards [sector_norm a, (sector_im a).eventually (eventually_ge_atTop 1),
    (sector_im a).eventually (eventually_ge_atTop (c * b ^ n))]
    with z hz h1 h2
  have hy : 0 ≤ z.im := le_trans (by norm_num) h1
  have hR : 1 ≤ b * z.im := one_le_mul_of_one_le_of_one_le (le_max_left ..) h1
  apply (hb _ hR z (hz.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hy))).trans
  rw [mul_pow, ← mul_assoc, pow_succ']
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hy _)

/-- Quantitative disjointness from the real subspace in terms of conditioning. -/
lemma Opposed.real_bound {G : Fil ι} (ho : Opposed w B G)
    {g : Matrix ι ι ℂ} (hg : Ortho w B G g)
    {v x : ι → ℂ} (hv : star v = v) (hx : x ∈ G 1) :
    ‖v‖ ≤ ‖g‖ * (‖g⁻¹‖ * ‖v - x‖) := by
  have h' : ‖g⁻¹ *ᵥ v‖ ≤ ‖g⁻¹‖ * ‖v - x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    by_cases hi : w i < 1
    · have he := hg.toFrames.mem_iff.mp hx i hi
      simpa [mulVec_sub, he] using
        (norm_le_pi_norm _ i).trans (linfty_opNorm_mulVec g⁻¹ (v - x))
    · have he := (ho.mem_iff_star_coords hg).mp hx i (by omega)
      have hs : ‖v - star x‖ = ‖v - x‖ := by simpa [hv] using norm_star (v - x)
      simpa [mulVec_sub, he, hs] using
        (norm_le_pi_norm _ i).trans (linfty_opNorm_mulVec g⁻¹ (v - star x))
  calc
    _ = ‖g *ᵥ g⁻¹ *ᵥ v‖ := by rw [mat_mulVec_inv hg.isUnit]
    _ ≤ _ := (linfty_opNorm_mulVec ..).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _))

/-- A real monodromy-invariant vector cannot belong to level 1,
even for the limiting filtration where opposition was not asserted. -/
theorem Cusp.eq_zero_limit (h : Cusp w B M F)
    (ho : ∀ᶠ z in high, Opposed w B (F z))
    {v : ι → ℂ} (hr : star v = v) (hi : M *ᵥ v = v) (hv : v ∈ limitFil w M F 1) :
    v = 0 := by
  obtain ⟨d,E,hd,_,he⟩ := h.transport
  obtain ⟨n,hn⟩ := h.ortho_growth 0
  obtain ⟨m,hm⟩ := h.quasi.poly.sector_growth 0
  have ht : Tendsto (fun z => z.im ^ (n+n+m) * Real.exp (-d * z.im) * ‖v‖)
      (sector 0) (𝓝 0) := by
    have t := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+n+m : ℕ) : ℝ) d hd
    simpa only [Function.comp_def, Real.rpow_natCast, zero_mul] using
      ((t.comp (sector_im 0)).mul_const ‖v‖)
  have := sector_neBot (show (0:ℝ) ≤ 0 from le_rfl)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [hn, hm, he.filter_mono (sector_le_high 0),
    ho.filter_mono (sector_le_high 0), (sector_im 0).eventually (eventually_ge_atTop 0)]
    with z hn hm he ho hy
  obtain ⟨g,hg⟩ := ho.polar
  let x := (twist M z * E z) *ᵥ v
  have hx : x ∈ F z 1 := by
    rw [he.2.2]
    exact mulVec_mem_pushFil _ hv
  have hsub : x - v = twist M z *ᵥ (E z - 1) *ᵥ v := by
    rw [sub_mulVec, one_mulVec, mulVec_sub, h.quasi.fixed hi, mulVec_mulVec]
  have hg' : ‖g‖ ≤ z.im ^ n :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hn g hg)
  have hg'' : ‖g⁻¹‖ ≤ z.im ^ n :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hn g hg)
  have he' : ‖E z - 1‖ ≤ Real.exp (-d * z.im) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans he.2.1
  have hs : ‖v - x‖ ≤ z.im ^ m * (Real.exp (-d * z.im) * ‖v‖) := by
    rw [norm_sub_rev, hsub]
    apply (linfty_opNorm_mulVec ..).trans
    gcongr
    apply (linfty_opNorm_mulVec ..).trans
    gcongr
  apply (ho.real_bound hg hr hx).trans
  simp only [pow_add,mul_assoc]
  gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
