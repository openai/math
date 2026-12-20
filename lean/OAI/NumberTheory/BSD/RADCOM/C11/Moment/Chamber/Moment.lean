module

public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Algebra

noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
open Matrix MeasureTheory Filter Energy
open scoped Matrix.Norms.Frobenius Topology ENNReal

attribute [local instance] binENorm

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → GVal} {v : α → ℝ}
    {u : ℝ} {c : Chamber} {β : Beta}

local notation "T" => trial c β μ g v

variable (hg : GradeLaw u μ g)
include hg

lemma uniformly {P : ℕ → TBin → Prop} (h : ∀ t, ∀ᶠ n in atTop, P n t) :
    ∀ᶠ n in atTop, ∀ᵐ x ∂μ, P n (g x).t := by
  obtain ⟨s, hs⟩ := hg.t_mem
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun t _ ↦ h t)]
    with n hn using hs.mono fun _ hx ↦ hn _ hx

lemma ν_le : ∃ k : ℝ≥0∞, k ≠ ∞ ∧ (T).ν ≤ k • μ := by
  obtain ⟨s, hs⟩ := hg.t_mem
  obtain ⟨k, hk⟩ := (s.finite_toSet.image c.R).bddAbove
  exact ⟨ENNReal.ofReal k, ENNReal.ofReal_ne_top, by
    rw [← withDensity_const]
    exact withDensity_mono (hs.mono fun _ hx ↦
      ENNReal.ofReal_le_ofReal (hk (Set.mem_image_of_mem _ hx)))⟩

lemma memLp_trial {p} {E : Type} [NormedAddCommGroup E]
    {f : α → E} (hf : MemLp f p μ) : MemLp f p (T).ν := by
  obtain ⟨_, h, h'⟩ := ν_le (c := c) (β := β) (v := v) hg
  exact hf.of_measure_le_smul h h'

omit hg in
lemma aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p}
    {f k : α → E} (hf : MemLp f p μ) (hk : MemLp k ∞ μ) (hv : MemLp v p μ) :
    MemLp (fun x ↦ f x + v x • k x) p μ := hf.add (hv.smul hk)

lemma memLp_S {p} (hp : p ≤ 2) (hv : MemLp v p μ) :
    MemLp (fun x ↦ c.S (g x) (v x)) p μ := by
  have := hg.prob
  exact aux (hg.g_memLp.mono_exponent hp) (hg.memLp_map_t c.h ∞) hv

lemma memLp_s {p} (hp : p ≤ 2) (hv : MemLp v p μ) : MemLp (T).s p μ :=
  (symmetrize β).toContinuousLinearMap.lipschitzWith.comp_memLp
    (map_zero _) (memLp_S (c := c) hg hp hv)

variable (hok : ∀ᵐ x ∂μ, c.Good β (g x).t)
include hok

omit hg in
lemma le_ν : μ ≤ (T).ν :=
  le_of_eq_of_le (withDensity_one (μ := μ)).symm (withDensity_mono <|
    hok.mono fun _ hx ↦ ENNReal.one_le_ofReal.mpr hx.large)

lemma integral_ν (f : α → ℝ) :
    ∫ x, f x ∂(T).ν = ∫ x, c.R (g x).t * f x ∂μ := by
  have hm := (hg.memLp_map_t c.R 1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine (integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f).trans ?_
  apply integral_congr_ae
  filter_upwards [hok] with x hx using by rw [ENNReal.toReal_ofReal hx.R_pos.le, smul_eq_mul]

lemma rank : (T).rank = (c.n : ℝ)^2 := by
  have := hg.prob
  have hR : ∫ x, c.R (g x).t ∂μ = (c.n : ℝ)^2 := by
    have hi i := memLp_one_iff_integrable.mp (hg.entry_r_memLp i i 1)
    have hij := ((hi 0).sub (hi 1)).const_mul c.sn
    have hd := memLp_one_iff_integrable.mp (hg.det_memLp 1)
    simp_rw [R_eq]
    rw [integral_sub _ hd, integral_add (integrable_const _) _,
      integral_const_mul, integral_sub (hi 0) (hi 1), hg.det, hg.entry_mean_r, hg.entry_mean_r]
    simp
    · exact hij
    · exact (integrable_const _).add hij
  simpa [Trial.rank, hR] using integral_ν (v := v) hg hok (fun _ ↦ 1)

omit hok in
lemma pos_L2 (hv : MemLp v 1 μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (X : β.Form (Fin 2)) (hx : ∀ᵐ x ∂μ, X.dot (symmetrize β (c.h (g x).t)) ≤ 0) :
    MemLp (fun x ↦ (X.dot ((T).s x))⁺) 2 (T).ν := by
  apply memLp_trial hg
  apply (hg.linear_g_memLp (X.dot.comp (symmetrize β))).mono
  · have hs : AEStronglyMeasurable (T).s μ := (memLp_s hg (by norm_num) hv).aestronglyMeasurable
    exact (X.dot.continuous_of_finiteDimensional.comp_aestronglyMeasurable hs).sup
      aestronglyMeasurable_const
  · filter_upwards [hnn, hx] with x hn h
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    refine sup_le (le_trans ?_ (le_abs_self _)) (norm_nonneg _)
    simp [trial, score]
    exact mul_nonpos_of_nonneg_of_nonpos hn h

lemma valid (hv : Integrable v μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ v x) : (T).Valid := by
  have := hg.prob
  replace hv := memLp_one_iff_integrable.mpr hv
  constructor
  · obtain ⟨k,hk,h⟩ := ν_le (c := c) (β := β) (v := v) hg
    exact ⟨lt_of_le_of_lt (h _) (by simp [hk.lt_top])⟩
  · exact memLp_one_iff_integrable.mp (memLp_trial hg (memLp_s hg (by norm_num) hv))
  · exact c.A_pd β
  · norm_num [trial]
  · norm_num [trial]
  · exact pos_L2 hg hv hnn (c.A β) (hok.mono fun _ hx ↦ hx.neg.le)
  · have h := pos_L2 hg hv hnn (-c.B β) (hok.mono fun _ hx ↦ by simpa using hx.pos.le)
    simp only [map_neg, LinearMap.neg_apply] at h
    exact h

variable {E : β.Euler (Fin 2)}

lemma v_L2 (ho : (T).Outcome E) : MemLp v 2 μ := by
  let k := (c.A β).dot.comp (symmetrize β)
  have hz := (ho.l2.mono_measure (le_ν hok)).sub (hg.linear_g_memLp k)
  have hp := hz.fun_mul (r := 2) (hg.memLp_map_t (fun t ↦ (k (c.h t))⁻¹) ∞)
  refine (memLp_congr_ae ?_).mp hp
  filter_upwards [hok] with x hx
  change (k ((g x).g + v x • c.h (g x).t) - _) * _ = v x
  rw [map_add, add_sub_cancel_left, map_smul, smul_eq_mul, mul_assoc,
    mul_inv_cancel₀, mul_one]
  exact hx.neg.ne

lemma z_mean (ho : (T).Outcome E) : ∫ x, c.z (g x) (v x) ∂μ = 0 := by
  rw [← ho.zero (β.sq (Pi.single 0 1)), Trial.μ, integral_ν hg hok]
  congr 1
  ext x
  simp [z, S, trial, β.sq_dot, score, symmetrize_quad, quadM, -map_add, -map_smul]

lemma w_mean (ho : (T).Outcome E) (hs : E.IsSymm) :
    E (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) ≤
      ∫ x, c.w β (g x) (v x) ∂μ := by
  have h := ho.cost (memLp_trial hg (memLp_s hg le_rfl (v_L2 hg hok ho)))
  apply le_of_mul_le_mul_left _ (show 0 < factor by norm_num [factor])
  rw [← probe_euler _ c hs]
  apply le_of_le_of_eq h
  rw [integral_ν hg hok, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg.g_symm, hg.t_symm] with x h₁ h₂
  rw [w, mul_left_comm factor]
  exact congrArg (c.R (g x).t * ·) (c.probe_cost _ _ (c.S_symm _ _ h₁ h₂))

omit hok

lemma entries (hv : MemLp v 2 μ) (i j) :
    MemLp (fun x ↦ c.S (g x) (v x) i j) 2 μ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.lipschitzWith.comp_memLp
    (map_zero _) (memLp_S hg le_rfl hv)

lemma int_z (hv : MemLp v 2 μ) : Integrable (fun x ↦ c.z (g x) (v x)) μ :=
  (hg.memLp_map_t c.R 2).integrable_mul (entries hg hv 0 0)

lemma int_w (hv : MemLp v 2 μ) : Integrable (fun x ↦ c.w β (g x) (v x)) μ := by
  have h := entries (c := c) hg hv
  simp only [w, GVal.q, sq]
  exact (hg.memLp_map_t c.R ∞).integrable_mul <| memLp_one_iff_integrable.mpr <|
    ((h 0 0).integrable_mul (h 1 1)).sub
      (((h 0 1).integrable_mul (h 0 1)).const_mul _)

variable {n : ℕ}
  (hgood : ∀ pos, ∀ᵐ x ∂μ, (mk pos n).Good β (g x).t)
  (ho : ∀ pos, ((mk pos n).trial β μ g v).Outcome E)

include hgood ho

lemma expectation (hn : 0 < n) : ∫ x, v x ∂μ = u := by
  have := hg.prob
  have hv := v_L2 hg (hgood true) (ho true)
  have heq := integral_congr_ae (μ := μ)
    ((eventually_all.mpr hgood).mono (fun x hx ↦ z_pair n (g x) (v x)
      (fun pos ↦ (hx pos).R_pos)))
  have hi i : Integrable (fun x ↦ (g x).g 0 0 * (g x).r i i) μ :=
    (hg.entry_g_memLp 0 0).integrable_mul (hg.entry_r_memLp i i 2)
  have hm := hg.mixed (Pi.single 0 1) (Pi.single 0 1)
  have hq := hg.mixed (Pi.single 0 1) (Pi.single 1 1)
  simp [quadM, -realM_apply] at hm hq
  rw [integral_sub (int_z hg hv) (int_z hg hv),
    z_mean hg (hgood _) (ho _), z_mean hg (hgood _) (ho _),
    integral_const_mul, integral_sub _ (hv.integrable (by norm_num)),
    integral_sub (hi 0) (hi 1), hm, hq] at heq
  · symm; simpa [hn.ne', sub_eq_zero] using heq.symm
  · exact (hi 0).sub (hi 1)

lemma penalty_bound (hs : E.IsSymm)
    (he : E (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) =
      (n:ℝ)^2 * ∫ x, GVal.q β (g x).g ∂μ)
    {ε : ℝ} (herr : ∀ pos, ∀ᵐ x ∂μ, (mk pos n).err β (g x).t ≤ ε) :
    ∫ x, (g x).penalty β (v x) ∂μ ≤ ε * ∫ x, v x ^ 2 ∂μ := by
  have hv := v_L2 hg (hgood true) (ho true)
  have hl := add_le_add (w_mean hg (hgood true) (ho true) hs)
    (w_mean hg (hgood false) (ho false) hs)
  rw [he, ← integral_add (int_w hg hv) (int_w hg hv)] at hl
  have hi₁ := (hg.integrable_q β).const_mul ((n:ℝ)^2)
  have hi₂ := hg.integrable_penalty β hv
  have hi₃ : Integrable (fun x ↦ ε * v x ^ 2) μ := by
    simp only [sq]; exact (hv.integrable_mul hv).const_mul ε
  have hpt : ∀ᵐ x ∂μ,
      (mk true n).w β (g x) (v x) + (mk false n).w β (g x) (v x) ≤
      2 * ((n:ℝ)^2 * GVal.q β (g x).g - (g x).penalty β (v x) + ε * v x ^ 2) := by
    filter_upwards [hg.t_symm, eventually_all.mpr hgood, eventually_all.mpr herr]
      with x hx hg he using w_pair _ _ _ _ _ hx (fun p ↦ (hg p).R_pos) he
  have h := hl.trans (integral_mono_ae ((int_w hg hv).add (int_w hg hv))
    (((hi₁.sub hi₂).add hi₃).const_mul 2) hpt)
  rw [integral_const_mul] at h
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add _ hi₃, integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul] at h
  · linarith only [h]
  · exact hi₁.sub hi₂

omit hg hgood ho

public theorem chamber_service : ChamberTheorem where
  claim {α} _ {μ g v β u e} hg hv hnn hs he ht := by
    have hgood (pos) := uniformly hg (eventually_good β pos)
    have pair (ε : ℝ) (hε : 0 < ε) :
        MemLp v 2 μ ∧ (∫ x, v x ∂μ = u) ∧
          ∫ x, (g x).penalty β (v x) ∂μ ≤ ε * ∫ x, v x ^ 2 ∂μ := by
      have herr (pos) : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, (mk pos n).err β (g x).t ≤ ε :=
        uniformly hg fun t ↦ (err_tendsto β pos t).eventually (ge_mem_nhds hε)
      obtain ⟨n, hn, hg', he', ht'⟩ := ((eventually_gt_atTop 0).and ((eventually_all.mpr hgood).and
        ((eventually_all.mpr herr).and (eventually_all.mpr ht)))).exists
      have ho (pos) : ((mk pos n).trial β μ g v).Outcome ((n:ℝ)^2 • e) := by
        have hr := rank (v := v) hg (hg' pos)
        rw [← hr]
        exact ht' pos (valid hg (hg' pos) hv hnn) hr
      refine ⟨v_L2 hg (hg' true) (ho true), expectation hg hg' ho hn,
        penalty_bound hg hg' ho (hs.smul _) ?_ he'⟩
      simp [he]
    refine ⟨(pair 1 one_pos).1, (pair 1 one_pos).2.1, ?_⟩
    rw [← zero_mul (∫ x, v x ^ 2 ∂μ)]
    have hd : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto (hd.mul_const _)
    filter_upwards [self_mem_nhdsWithin] with t ht using (pair t ht).2.2

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
