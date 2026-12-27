module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Truncate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Circ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay

/-!
# Summability of interval costs on circles

The common core of the determinant disk identity and the torsion
comparison: **from a uniform (normalized) bound on filling costs
at all jet lengths at some fixed scale, infer mean control of a
summable series of interval costs on the circle**.

Each dyadic log-scale comparison uses a Fourier block length chosen
as a function of the scale, long enough that boundary error per site
is summably small, short enough that the Fourier gauge cost fits in
the log-scale slack. On finite sets of scales, work simultaneously
with all these block sizes by taking a common multiple, so that
the interval costs on the jet side can be summed using a *single*
jet length.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen.JImpl

open Vol

open Vol.Ban Filter
open scoped ENNReal Topology

set_option autoImplicit false

variable {P : Probe}

variable [P.Saturated]

open Det Potential MeasureTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {m n t : ℕ}
variable {X Y : Ban ℂ P} (f : Wheel X Y) (g : Wheel Y X)

/-- Upper envelope (to use Borel majorants). -/
def upper (b : ℝ) (z : ℂ) : ℝ≥0∞ :=
  limsup (fun w ↦ alpha (val f w) (val g w) (b/4) b) (𝓝 z)

lemma upper_meas (b : ℝ) : Measurable (upper f g b) := by
  refine UpperSemicontinuous.measurable ?_
  intro z a ha
  obtain ⟨a',ha',hlt⟩ := exists_between ha
  filter_upwards [eventually_eventually_nhds.mpr (eventually_lt_of_limsup_lt ha')] with w hw
  exact lt_of_le_of_lt (limsup_le_of_le (h := Eventually.mono hw fun _ ↦ le_of_lt)) hlt

lemma le_upper (b : ℝ) (z : ℂ) :
    alpha (val f z) (val g z) (b/4) b ≤ upper f g b z :=
  le_limsup_of_frequently_le (fun h ↦ h.self_of_nhds le_rfl)

lemma upper_le (b : ℝ) (z : ℂ) :
    upper f g b z ≤ alpha (val f z) (val g z) (b/4 - 2) b := by
  let A := alpha (val f z) (val g z) (b/4 - 2) b
  have hf : Tendsto (fun w ↦ ocost (val f w - val f z) (-b)) (𝓝 z) (𝓝 0) :=
    tendsto_iff_ocost.mp (f.continuous.tendsto z) _
  have hg : Tendsto (fun w ↦ ocost (val g w - val g z) (-b)) (𝓝 z) (𝓝 0) :=
    tendsto_iff_ocost.mp (g.continuous.tendsto z) _
  have e := (((tendsto_const_nhds (x := A)).add hf).add hg).limsup_eq
  rw [add_zero, add_zero] at e
  refine (limsup_le_limsup (Eventually.of_forall fun w ↦ ?_)).trans e.le
  have h := alpha_change (val f w) (val f z) (val g w) (val g z) (b/4 - 2) b
  rw [sub_add_cancel] at h
  exact h

namespace Grid
variable (S : Grid m n t)

lemma alpha_loop (a b : ℝ) :
    alpha (S.diag f) (S.diag g) (a + Real.log n) b ≤
      alpha (S.loop f) (S.loop g) a b := by
  refine alpha_retract ?_ ?_ ?_ (S.ocost_inv _) (S.ocost_inv _) (S.ocost_U _) (S.ocost_U _) a b
  all_goals simp [loop]

end Grid

/-- Good Fourier blocklength. -/
structure Fits (p q : Growth) (b : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  slack : b/5 + 2 + Real.log n ≤ b/4 - 2
  cost : p b + q b ≤ n * b⁻¹

lemma exists_fits (p q : Growth) : ∀ᶠ b in atTop, ∃ n, Fits p q b n := by
  let P := Growth.id * (p+q)
  filter_upwards [eventually_ge_atTop (200 : ℝ),
    (P+2).eventually_le_exp_mul (by norm_num : (0:ℝ) < 1/100)] with b hb he
  have hb' : 0 < b := by linarith
  let n := ⌈P b + 1⌉₊
  have hp := P.nonneg b
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have hl : Real.log n ≤ 1/100 * b := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    refine (Nat.ceil_lt_add_one (by linarith)).le.trans ?_
    simp at he
    linarith
  refine ⟨n, hn, by linarith, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ hb', mul_comm]
  have := (show P b ≤ n from (le_add_of_nonneg_right zero_le_one).trans (Nat.le_ceil _))
  simpa [P, hb'.le] using this

variable {p q : Growth} {b r : ℝ} {f g}

lemma Grid.alpha_diag (S : Grid m n t) (hf : Edge f p) (hg : Edge g q)
    (hb : 0 ≤ b) (h : Fits p q b n) :
    alpha (S.diag f) (S.diag g) (b/4 - 2) b ≤
      alpha (cut f m) (cut g m) (b/5) b + m * ENNReal.ofReal b⁻¹ := by
  refine (alpha_mono _ _ h.slack _).trans ((S.alpha_loop f g _ _).trans ?_)
  refine (alpha_change _ (cut f m) _ (cut g m) _ _).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (S.compare f _) (S.compare g _)).trans ?_)
  rw [← mul_add]
  have em : (m : ℝ≥0∞) = t * n := by rw [← S.split, Nat.cast_mul]
  rw [em, mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add (hf _ hb) (hg _ hb)).trans ?_)
  rw [← ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal h.cost

def jetR (f : Wheel X Y) (r : ℝ) (m : ℕ) := cut (scale f r) m

lemma grid_upper (S : Grid m n t) (hf : Edge f p) (hg : Edge g q)
    (hr : |r| ≤ 1) (hb : 0 ≤ b) (h : Fits p q b n) :
    ∑ j : Fin t × Fin n, upper f g b (r * sample S.u j.2) ≤
      alpha (jetR f r m) (jetR g r m) (b/5) b + m * ENNReal.ofReal b⁻¹ := by
  refine le_trans ?_ (S.alpha_diag (hf.scale _) (hg.scale _) hb h)
  rw [Grid.diag, Grid.diag, alpha_mapPi]
  simp_rw [scale_val _ hr]
  exact Finset.sum_le_sum fun j _ ↦ upper_le ..

lemma mp_sample (i : Fin n) : MeasurePreserving (fun u ↦ sample u i) (circ 0 1) (circ 0 1) := by
  simpa [norm_ζ (Nat.zero_le _ |>.trans_lt i.isLt), sample] using circ_affine 0 (ζ n ^ i.val)

lemma upper_mean (hf : Edge f p) (hg : Edge g q)
    (hr : r ∈ Set.Icc 0 1) (hb : 0 ≤ b) (h : Fits p q b n) (hd : n ∣ m) :
    m * ∫⁻ z, upper f g b z ∂circ 0 r ≤
      alpha (jetR f r m) (jetR g r m) (b/5) b + m * ENNReal.ofReal b⁻¹ := by
  obtain ⟨t, ht⟩ := hd
  rw [mul_comm n t] at ht
  have hm (i : Fin n) :
      MeasurePreserving (fun u ↦ r * sample u i) (circ 0 1) (circ 0 r) := by
    simpa [Function.comp_def, abs_of_nonneg hr.1] using
      (circ_affine 0 (r : ℂ)).comp (mp_sample i)
  calc
    _ = ∫⁻ u, ∑ j : Fin t × Fin n, upper f g b (r * sample u j.2) ∂circ 0 1 := by
      rw [lintegral_finsetSum]
      swap; · exact fun i _ ↦ (upper_meas f g b).comp (hm i.2).measurable
      simp_rw [(hm _).lintegral_comp (upper_meas f g b)]
      simp [ht]
    _ ≤ _ := by
      conv_rhs =>
        rw [← mul_one (_ + _), ← measure_univ (μ := circ 0 1), ← lintegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [circ_unit] with u hu
      exact grid_upper ⟨ht.symm, h.pos, u, hu⟩ hf hg (by simpa [abs_of_nonneg hr.1] using hr.2) hb h

/-- Summed upper envelope starting at log-scale `2^k`. -/
def envelope (f : Wheel X Y) (g : Wheel Y X) (k : ℕ) (z : ℂ) :=
  ∑' i : ℕ, upper f g (2^(i+k)) z

lemma envelope_meas (f : Wheel X Y) (g : Wheel Y X) (k : ℕ) :
    Measurable (envelope f g k) :=
  Measurable.tsum fun _ ↦ upper_meas ..

lemma cut_zero (h : Link f g) (m : ℕ) : cut f m ≫ cut g m = 0 := by
  simp [cut, ← Functor.map_comp, h.series]

lemma fill_le_envelope (h : Link f g) {k : ℕ} (hk : 2 ≤ k) (z : ℂ) {a : ℝ} (ha : 2^k ≤ a) :
    fill (val f z) (val g z) a ≤ envelope f g k z :=
  (fill_mono _ _ ha).trans ((fill_le_alpha (h.val z) hk).trans
    (ENNReal.tsum_le_tsum fun _ ↦ le_upper ..))

lemma fill_tendsto (h : Link f g) {k : ℕ} {z : ℂ} (hz : envelope f g k z ≠ ⊤) :
    Tendsto (fill (val f z) (val g z)) atTop (𝓝 0) :=
  tendsto_fill_of_alpha (h.val z) (k := k)
    ((ENNReal.tsum_le_tsum fun _ ↦ le_upper ..).trans_lt (lt_top_iff_ne_top.mpr hz)).ne

def smooth (k : ℕ) := ∑' i : ℕ, ENNReal.ofReal ((2^(i+k))⁻¹)

lemma tendsto_smooth : Tendsto smooth atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add (fun i ↦ ENNReal.ofReal ((2^i)⁻¹))
  simp_rw [← inv_pow, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  rw [ENNReal.tsum_geometric]
  apply ENNReal.inv_ne_top.mpr
  rw [Ne, tsub_eq_zero_iff_le, not_le, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Circle bound on summed upper envelopes. The bound decays into
the small filling cost `δ`, uniformly on radii satisfying the input jet
condition. -/
theorem envelope_estimate (hf : Edge f p) (hg : Edge g q) (hfg : Link f g) (hgf : Link g f)
    (a : ℝ) (δ : ℝ≥0∞) :
    ∀ᶠ k in atTop, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (∀ m, fill (jetR f r m) (jetR g r m) a + fill (jetR g r m) (jetR f r m) a ≤ m * δ) →
      ∫⁻ z, envelope f g k z ∂circ 0 r ≤ 20 * δ + smooth k := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop 6, hpow.eventually (eventually_ge_atTop (5*(a+5))),
    eventually_forall_ge_atTop.mpr (hpow.eventually (exists_fits p q))] with k hk ha hfit r hr h
  choose N hN using fun i ↦ hfit (i+k) (by omega)
  unfold envelope
  rw [lintegral_tsum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let m := ∏ i ∈ s, N i
  have hm : 0 < m := Finset.prod_pos fun i _ ↦ (hN i).pos
  apply (ENNReal.mul_le_mul_iff_right (a := (m : ℝ≥0∞)) (by positivity) (by simp)).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi ↦ upper_mean hf hg hr (by positivity) (hN i)
    (Finset.dvd_prod_of_mem _ hi)).trans ?_
  rw [Finset.sum_add_distrib, mul_add, mul_left_comm (m : ℝ≥0∞) 20, ← Finset.mul_sum]
  refine add_le_add ((ENNReal.sum_le_tsum s).trans ?_) (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s))
  refine (alpha_sum_le (cut_zero (Link.scale hfg r) m) (cut_zero (Link.scale hgf r) m)
    hk (t := a) (by linarith)).trans (mul_le_mul' le_rfl (h m))
  exact fun _ ↦ (upper_meas ..).aemeasurable

lemma envelope_tail {μ : Measure ℂ} {k : ℕ} (h : ∫⁻ z, envelope f g k z ∂μ ≠ ⊤) :
    Tendsto (fun i ↦ ∫⁻ z, envelope f g i z ∂μ) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have e (i : ℕ) : ∫⁻ z, envelope f g i z ∂μ = ∑' j : ℕ, ∫⁻ z, upper f g (2^(j+i)) z ∂μ :=
    lintegral_tsum fun _ ↦ (upper_meas ..).aemeasurable
  rw [e] at h
  simpa only [e, add_assoc, Function.comp_def] using ENNReal.tendsto_sum_nat_add _ h

end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
