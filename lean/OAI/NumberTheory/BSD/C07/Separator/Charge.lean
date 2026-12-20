module

public import OAI.NumberTheory.BSD.C07.Trial.Reading
public import OAI.NumberTheory.BSD.C07.Separator.Weights
public import OAI.NumberTheory.BSD.C07.Separator.WeightedRates

/-!
# Charging the signal separator

Combines cost selection, coarea and signal extraction.
We work on a single box in abstract rank-lattice trials (Ctx).
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial BSD.Separator MeasureTheory Filter Set Topology HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace ENNReal symmDiff

variable {L : Type*} [RankLat L]

section Stone

variable (D : Stone L) (c : L → ℝ≥0∞)

open Classical in
private def charge (s : Set D.Ω) : ℝ≥0∞ :=
  if D.Accessible s then c (D.cut s) else ∞

private lemma rep {s : Set D.Ω} {x : L} (h : D.Represents x s) :
    charge D c s = c x := by
  rw [charge, ite_eq_left h.accessible, h.cut_eq]

private lemma submod (hc : ∀ x y, c (x ⊔ y) + c (x ⊓ y) ≤ c x + c y) (s t : Set D.Ω) :
    charge D c (s ∪ t) + charge D c (s ∩ t) ≤ charge D c s + charge D c t := by
  classical
  by_cases hs : D.Accessible s
  · by_cases ht : D.Accessible t
    · have hs := hs.represents
      have ht := ht.represents
      rw [rep _ _ (hs.sup ht), rep _ _ (hs.inf ht), rep _ _ hs, rep _ _ ht]
      exact hc _ _
    · rw [charge.eq_def D c t, ite_eq_right ht, add_top]; exact le_top
  · rw [charge.eq_def D c s, ite_eq_right hs, top_add]; exact le_top

private lemma pass (hc : LowerSemicontinuous c)
    {R : ℝ≥0∞} {s : ℕ → Set D.Ω} {t : Set D.Ω}
    (hs : ∀ n, charge D c (s n) < R)
    (ht : Tendsto (fun n => D.mass (s n ∆ t)) atTop (𝓝 0))
    {x : L} (hx : D.Represents x t) :
    c x ≤ R := by
  classical
  have hr n : D.Represents (D.cut (s n)) (s n) := by
    refine Stone.Accessible.represents ?_
    by_contra h
    simpa [charge, h] using hs n
  have h : Tendsto (fun n => D.cut (s n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [fun n => (hr n).dist_eq hx]
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine (hc.isClosed_preimage R).mem_of_tendsto h (Eventually.of_forall fun n => ?_)
  change c _ ≤ R
  rw [← rep _ c (hr n)]
  exact (hs n).le

end Stone

private lemma selectHits (c : Sig → ℕ → ℝ → ℝ≥0∞) {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hc : ∀ k i, Bill (volume.restrict (Ioo x (2*x))) (c k i) (ENNReal.ofReal (x*q))) :
    ∃ e ∈ Ioo x (2*x), ∃ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞)⁻¹ * ∑ k, ∑ i ∈ Finset.range n, c k i e < ENNReal.ofReal (16*q) := by
  refine Bill.select (c := ENNReal.ofReal (8*(x*q))) ?_ ?_
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  · refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ((Bill.sum _ (fun k => Bill.sum _ (hc k))).scale _).relax ?_
    simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul,
      show Fintype.card Sig = 8 by decide]
    rw [mul_left_comm, ENNReal.inv_mul_cancel_left (by positivity) (by simp),
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 8 by norm_num)]
    simp
  · rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) (by linarith))]
    nlinarith

private lemma strict {q w a b : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hb : 0 < b) :
    Fintype.card Sig * ENNReal.ofReal w + ENNReal.ofReal (16*q) <
      ENNReal.ofReal (32/b*(q+w)) * ENNReal.ofReal (a+b-a) := by
  rw [show Fintype.card Sig = 8 by decide,
    show ((8 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), add_sub_cancel_left,
    mul_right_comm (32/b), div_mul_cancel₀ _ hb.ne',
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- Signal level cost bound.

The pullback `v` of the covector to the raw system may depend measurably
on the outcome, provided its weight layers have cheap representatives.
This will handle coset relabeling.

Cost bound applies to the representative of the level event, which
will be a slot profile cut. -/
public theorem charged_signal {B : Box} {C : Ctx B L} (O : Reading C)
    (c : L → ℝ≥0∞) (hz : c ⊥ = 0)
    (hs : ∀ x y, c (x ⊔ y) + c (x ⊓ y) ≤ c x + c y)
    (hc : LowerSemicontinuous c)
    (v : O.D.Ω → ℍ) (vm : Measurable v) (hv : ∀ p, ‖v p‖ ≤ 1)
    {w : ℝ} (hw : 0 ≤ w)
    (hvw : ∀ k t, ∃ x, O.D.Represents x {p | t ≤ weight k (v p)} ∧ c x ≤ ENNReal.ofReal w)
    {m : ℝ} {d : Dial} (hd : Tuned m B d)
    {q : ℝ} (hq : 0 < q)
    (hb : ∀ i k, Bill (volume.restrict (Ioo (low m B) (2*low m B)))
      (fun e => c (C.hit (C.batch (index d hd.rat i)) e k)) (ENNReal.ofReal (low m B*q))) :
    ∃ e ∈ Ioo (low m B) (2*low m B), ∃ r ∈ Ioo (base d e) (base d e + gap m),
      ∀ x, O.D.Represents x {p | r < signal d e (O.t p) (O.u p) ⟪v p, O.γ p⟫} →
        c x ≤ ENNReal.ofReal (32 / gap m * (q+w)) := by
  let x k i e := C.hit (C.batch (index d hd.rat i)) e k
  obtain ⟨e, he, hs'⟩ := selectHits (fun k i e => c (x k i e)) hq hd.low_pos (fun k i => hb i k)
  have hg := hd.good (Ioo_subset_Icc_self he)
  have hx k i := O.D.represents_truth (show x k i e ∈ O.D from O.hit_mem
    (by rw [O.ok.dial_index]; exact hg) k)
  let A k i := O.D.truth (x k i e)
  let g k p := d.rate e k (O.t p) (O.u p) (O.γ p)
  have hr k : TendstoInMeasure O.D.mass (freq (A k)) atTop (g k) :=
    O.rates hd.rat hg k
  let b k p := weight k (v p)
  have hm : Measurable (fun p => ∑ k, b k p * g k p) := by
    simp only [b, g, sum_weight_rate, signal, coeff, zeta]
    fun_prop
  have hw' (k : Sig) (t : ℝ) :
      charge O.D c {p | t ≤ weight k (v p)} ≤ ENNReal.ofReal w := by
    obtain ⟨y,hy,h⟩ := hvw k t
    rwa [rep _ _ hy]
  have hs'' : ∃ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞)⁻¹ * ∑ k, ∑ i ∈ Finset.range n, charge O.D c (A k i) ≤
        ENNReal.ofReal (16 * q) := by
    simp only [A, fun k i => rep _ c (hx k i)]
    exact hs'.mono fun _ h => h.le
  obtain ⟨r,hr,s,hcost,hlim⟩ := weighted_level
    ((rep O.D c O.D.represents_bot).trans hz) (submod _ _ hs)
    (fun k p => weight_range k (hv p)) hr hm.aemeasurable hw' hs''
    (base_pos d (hd.low_pos.trans he.1)).le (strict hq hw (gap_pos hd.ten))
  simp only [g, sum_weight_rate] at hlim
  exact ⟨e, he, r, hr, fun _ => pass _ c hc hcost hlim⟩

end OAI.NumberTheory.BSD.C07.Separator
