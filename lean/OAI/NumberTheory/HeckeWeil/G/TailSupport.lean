module
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Mills

/-!
# Pairing with an indicator

A top cut attains the call bound. In particular in probability
units, against a centered Gaussian the pairing is bounded above by
standard deviation times the standard-normal density (at z with
tail equal to the indicator proportion).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR MeasureTheory ProbabilityTheory M.Gauss Set

variable {X : Type*} [Flags X] {x : X}

section
variable [CutTheory X] [ScoreTheory X]

lemma ind_pair_call (x : X) (u : Obj X) (t : ℝ) :
    pair (ind u) x ≤ call 0 x t + t * len u ∧
    (u = cut x t → pair (ind u) x = call 0 x t + t * len u) := by
  obtain ⟨S, h, hx, hu⟩ := exists_maxFlat_pair x (ind u)
  obtain ⟨μ, sc⟩ := h.scores
  have := sc.finite
  have hj := h.shift_mem hx (-t)
  have hk := h.sup_mem hj h.flat.zero_mem
  have hi := sc.integral_mul hu hj
  rw [one_mul, pair_shift_right, len_ind, neg_mul, ← sub_eq_add_neg] at hi
  rw [← sub_le_iff_le_add, ← sub_eq_iff_eq_add, ← hi, call_left, gap_eq_sup,
    len_zero, sub_zero, ← one_mul (len _), ← sc.integral hk]
  constructor
  · refine integral_mono_ae ((sc.lp hu).integrable_mul (sc.lp hj))
      ((sc.lp hk).integrable (by norm_num)) ?_
    filter_upwards [sc.ae_sup hj h.flat.zero_mem, sc.ae_zero, sc.ae_ind hu] with ω he he' hb
    rw [he, he']
    rcases hb with h0 | h1
    · rw [h0, zero_mul]; exact le_max_right ..
    · rw [h1, one_mul]; exact le_max_left ..
  · rintro rfl
    apply integral_congr_ae
    filter_upwards [sc.ae_sup hj h.flat.zero_mem, sc.ae_zero, sc.ae_shift hx (-t),
      sc.ae_ind hu, sc.seen_cut hx t] with ω he he' hs hb heq
    rw [he, he', hs]
    replace heq : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := iff_of_eq heq
    rcases hb with h0 | h1
    · have : ω x < t := lt_of_not_ge fun h => zero_ne_one (h0.symm.trans (heq.mpr h))
      rw [h0, zero_mul, max_eq_right (by linarith)]
    · rw [h1, one_mul, max_eq_left (by linarith [heq.mp h1])]

end

lemma gauss_std (s : ℝ) :
    gauss s = (gaussianReal 0 1).map (s * ·) := by
  simpa [gauss] using (gauss_scale 1 s).symm

lemma Normal.call_add (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    call 0 x (z * size x) + z * size x * tail z = dens z * size x := by
  rw [normal_iff.mp h, gauss_std, strike_scale hp, mul_div_cancel_right₀ _ hp.ne',
    ← excess_rec0, excess_eq z 1 one_ne_zero]
  simp only [pow_one, strike]
  ring

lemma Normal.len_cut [LawTheory X] [StrikeAPI] [CutTheory X]
    (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    len (cut x (z * size x)) = tail z := by
  rw [← tail_displ, h.displ_eq, gauss_std, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  unfold tail
  congr 1
  ext y
  simp [hp, hp.ne']

variable [CutTheory X]

lemma Normal.ind_pair_le [ScoreTheory X] (h : Normal x) (hp : 0 < size x)
    {u : Obj X} {z : ℝ} (hu : len u = tail z) :
    pair (ind u) x ≤ dens z * size x :=
  (ind_pair_call x u (z * size x)).1.trans_eq (by rw [hu, h.call_add hp])

variable [LawTheory X] [StrikeAPI]

lemma Normal.cut_pair [ScoreTheory X] (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    pair (ind (cut x (z * size x))) x = dens z * size x :=
  ((ind_pair_call ..).2 rfl).trans (by rw [h.len_cut hp, h.call_add hp])

omit [StrikeAPI] in
lemma continuous_tail_probability {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun t => μ.real (Ici t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨a, ha⟩ := exists_lt t
  simpa using ((integrableOn_const (C := (1 : ℝ)) (s := Ici a)
    (μ := μ) (hs := measure_ne_top _ _)).continuousOn_Ici_primitive_Ici.continuousAt
      (Ici_mem_nhds ha))

lemma Normal.continuous_cut (h : Normal x) (hp : 0 < size x) :
    Continuous (cut x) := by
  have : NullSingletonClass (gauss (size x)) :=
    nullSingletonClass_gaussianReal (by positivity)
  have hc : Continuous (fun t => len (cut x t)) := by
    simp only [← tail_displ, h.displ_eq]
    exact continuous_tail_probability
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have ht := (hc.tendsto t).dist tendsto_const_nhds (b := len (cut x t))
  rw [dist_self] at ht
  refine ht.congr (fun s => ?_)
  rw [Real.dist_eq]
  rcases le_total t s with hts | hst
  · rw [abs_sub_comm, ← dist_rank_of_le (antitone_cut x hts), abs_of_nonneg dist_nonneg]
  · rw [← dist_rank_of_le (antitone_cut x hst), abs_of_nonneg dist_nonneg, dist_comm]

end OAI.NumberTheory.HeckeWeil.G
