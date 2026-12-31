module

public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom

/-!
# Limit of squared distances and completeness for ordinary digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Scale


open Filter Set
open scoped Topology

variable {s : Scale} {p : ℕ} [Fact p.Prime]
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {a b c d t : ℝ} {U V : OShell p D}


/-- Pointwise convergence of antitone functions to a continuous function
implies locally uniform convergence. -/
lemma tendstoLocallyUniformly_of_antitone {ι : Type} {l : Filter ι} {f : ℝ → ℝ}
    {F : ι → ℝ → ℝ} (hf : Continuous f) (hF : ∀ᶠ i in l, Antitone (F i))
    (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    TendstoLocallyUniformly F f l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  have : {y | f y ∈ Ioo (f x - ε/2) (f x + ε/2)} ∈ 𝓝 x :=
    hf.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨a, b, hx, hmem, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds this
  have hab := hx.1.trans hx.2
  refine ⟨_, hmem, ?_⟩
  filter_upwards [hF, (h a).eventually_lt_const (hsub (left_mem_Icc.mpr hab)).2,
    (h b).eventually_const_lt (hsub (right_mem_Icc.mpr hab)).1] with i hi ha hb y hy
  obtain ⟨hl, hr⟩ := hsub hy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi hy.1, hi hy.2]

lemma tendsto_int {ι : Type} {l : Filter ι} {f : ℝ → ℝ} {F : ι → ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ᶠ i in l, Continuous (F i))
    (h : TendstoLocallyUniformly F f l) (a b : ℝ) :
    Tendsto (fun i => ∫ x in a..b, F i x) l (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := tendstoLocallyUniformly_iff_forall_isCompact.mp h (uIcc a b) isCompact_uIcc
  let δ := ε / (|b-a| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp H δ hδ] with i hi h
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  have : δ * (|b-a| + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have : δ * |b-a| < ε := by linarith
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const ?_) this
  intro x hx
  exact (dist_eq_norm ..).ge.trans (h x (uIoc_subset_uIcc hx)).le

/-- Diagonal selection. -/
lemma diagonal (s : Scale) (P : ℕ → ℕ → Prop) (h : ∀ n, ∀ᶠ i in s.l, P n i) :
    ∃ k : ℕ → ℕ, Tendsto k s.l atTop ∧ ∀ᶠ i in s.l, P (k i) i := by
  classical
  let k (i : ℕ) := Nat.findGreatest (P · i) (s.n i)
  refine ⟨k, tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [s.tends.eventually (eventually_ge_atTop n), h n] with i hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := (P · i)) (Nat.zero_le _) hi

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)] [s.Rate D]

local notation "G" => s.geom p D
local notation "g" i:max => physical p (D i)

lemma tendstoLocally_gap (hU : s.Valid U) (hV : s.Valid V) :
    TendstoLocallyUniformly
      (fun i t => (g i).gap ((g i).delta (s.n i * t) (U i)) (V i) / s.den i)
      (fun t => (G).gap ((G).delta t U) V) s.l := by
  refine tendstoLocallyUniformly_of_antitone ((G).continuous_gap_delta hU hV) ?_
    fun t => tendsto_gap (hU.delta t) hV
  filter_upwards [hU.eventually, hV.eventually, s.pos_den] with i hu hv hp x y h
  exact div_le_div_of_nonneg_right ((g i).antitone_gap_delta hu hv (by gcongr)) hp.le

lemma tendsto_dSq (hU : s.Valid U) (hV : s.Valid V) :
    Tendsto (fun i => (g i).dSq (U i) (V i) / s.den3 i) s.l (𝓝 ((G).dSq U V)) := by
  obtain ⟨a, b, _, h, h'⟩ := hU.pair hV
  rw [h.window.dSq_eq h'.window]
  let F (i : ℕ) (t : ℝ) :=
    (g i).gap ((g i).delta t (U i)) (V i) + (g i).gap ((g i).delta t (V i)) (U i)
  refine ((tendsto_int (F := fun i t => F i (s.n i * t) / s.den i) ?_ ?_ ?_
    0 (b-a)).const_mul 2).congr' ?_
  · exact ((G).continuous_gap_delta hU hV).add ((G).continuous_gap_delta hV hU)
  · filter_upwards [hU.eventually, hV.eventually] with i hu hv
    have : Continuous (F i) :=
      ((g i).continuous_gap_delta hu hv).add ((g i).continuous_gap_delta hv hu)
    exact (this.comp (continuous_const.mul continuous_id')).div_const _
  · simp_rw [F, add_div]
    exact (tendstoLocally_gap hU hV).add (tendstoLocally_gap hV hU)
  · filter_upwards [h.eventually_window, h'.eventually_window, s.pos_n,
      s.pos] with i hu hv hn hp
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left _ hn.ne',
        mul_zero, mul_sub, smul_eq_mul, hu.dSq_eq hv]
    unfold F den den3
    field_simp

lemma complete : (G).Complete := by
  intro a b hab U hw hc
  let V k := (G).clip a b (U k)
  have hv k : s.Between a b (V k) := between_clip hab (hw k).valid
  let ε (k : ℕ) := 1 / (k + 1 : ℝ)
  let P k i :=
    (IsShell (V k i) ∧ BetweenOn (s.n i * a) (s.n i * b) (V k i) (-logP p) 0) ∧
      ∀ m ∈ Iic k, (g i).rank (U m i) (V k i) / s.den i < (G).rank (U m) (U k) + ε k
  have hp k : ∀ᶠ i in s.l, P k i := by
    refine Eventually.and (hv k) ?_
    refine (eventually_all_finite (finite_Iic _)).mpr fun m _ => ?_
    apply (tendsto_rank (hw m).valid (hv k).valid).eventually_lt_const
    apply lt_of_le_of_lt ((G).rank_triangle (hw m).valid (hw k).valid (hv k).valid)
    have he : (G).rank (U k) (V k) = 0 := ((G).rank_comm ..).trans (hw k).rank_clip
    rw [he]
    gcongr
    unfold ε
    positivity
  obtain ⟨k, ht, hk⟩ := s.diagonal P hp
  let X i := V (k i) i
  have hx : s.Between a b X := hk.mono fun _ hi => hi.1
  refine ⟨X, hx.window, Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hc (δ/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((G).rank_nonneg (hw m).valid hx.valid)]
  refine lt_of_le_of_lt ?_ (show δ/2 + 0 < δ by linarith)
  have he : Tendsto (fun i => ε (k i)) s.l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  apply le_of_tendsto_of_tendsto (tendsto_rank (hw m).valid hx.valid)
    (he.const_add (δ/2))
  filter_upwards [hk, ht.eventually (eventually_ge_atTop m)] with i hi hm'
  exact (hi.2 m hm').le.trans (add_le_add_left (hN m hm _ (hm.trans hm')) _)

end OAI.NumberTheory.Langlands.Digit.Scale
