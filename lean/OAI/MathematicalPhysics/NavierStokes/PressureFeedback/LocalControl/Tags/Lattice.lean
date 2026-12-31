module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Plant
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Arithmetic of the tags

* Disjointness from other copies: the lattice offset (phase).
* Total duration in this slot: ancestors meeting it fit a *single* sparse
  lattice; descendants fit a geometric sum.
* Picking mesh width: even with arbitrary prescribed finite measures.

Cf. Paper III, “Separated clocks” (here taking whole cluster windows for
tags) and “Observation times”. We have picked an explicit mesh phase for
separation, taking advantage of the integral ratio. A whole range of
*mesh sizes* is then available for the observation-times averaging. All
frequencies and widths here have rates fixed by the separated params, and
the mesh size tuning has no effect on the rates. We can use the actual
window sizes and a finite averaging argument. We produce an envelope
(`exists_bonus`), budgeting the possible pulse heights at the same time as
arranging the timing, rather than calling for a particular measure
threshold.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LocalControl.Tags

open Analysis.AsymptoticField Filter Set _root_.MeasureTheory PhysicalTransfer
open IV.Age

/-! ## Budget for descendants -/

lemma geometric_copies (S : Set ℝ) {n : ℝ} (hn : Clock.Good n) :
    volume (⋃ a : ℕ, Clock.dnN n (a + 1) '' S) ≤ volume S := by
  have term (a : ℕ) :
      volume (Clock.dnN n a '' S) ≤ 2⁻¹ ^ a * volume S := by
    have h : Clock.dnN n a '' S ⊆
        (fun x => x + -Clock.start n a) ⁻¹' ((Clock.factor n a * ·) ⁻¹' S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [mem_preimage, ← sub_eq_add_neg, ← hn.upN_eq, hn.upN_dnN]
    refine (measure_mono h).trans ?_
    have hp := hn.factor_pos a
    rw [measure_preimage_add_right, Real.volume_preimage_mul_left hp.ne',
      abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp]
    apply mul_le_mul_left
    rw [← ENNReal.inv_pow, ENNReal.inv_le_inv, Clock.factor, ENNReal.ofReal_pow hn.sq_pos.le]
    refine pow_le_pow_left' ?_ a
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hn.two_le]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun a => term (a + 1))).trans ?_)
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ## Offset bands

Distance to the endpoint lies near a lattice of spacing m and offset q. -/

def Bands (m q w x : ℝ) : Prop :=
  ∃ i : ℕ, |x - m * (i + q)| ≤ w

lemma Bands.widen {m q w W x : ℝ} (h : Bands m q w x) (hw : w ≤ W) :
    Bands m q W x :=
  h.imp fun _ h => h.trans hw

lemma Bands.lower {m q w x : ℝ} (h : Bands m q w x)
    (hm : 0 < m) (hq : 1 / 3 ≤ q) (hw : w < m / 16) : m / 4 ≤ x := by
  obtain ⟨i, hi⟩ := h
  linarith only [(abs_le.mp hi).1, hw, hm,
    mul_le_mul_of_nonneg_left (hq.trans (le_add_of_nonneg_left (Nat.cast_nonneg i))) hm.le]

lemma Bands.clash {m q w x : ℝ} (h : Bands m q w x) (g : Bands m 0 w x)
    (hm : 0 < m) (hq : q ∈ Icc (1 / 3) (1 / 2)) (hw : w < m / 16) : False := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  obtain ⟨il, ir⟩ := abs_le.mp hi
  obtain ⟨jl, jr⟩ := abs_le.mp hj
  rcases le_or_gt j i with hij | hij
  · linarith only [il, jr, hw, hm, mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le (α := ℝ) |>.mpr hij) hq.1) hm.le]
  · have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith only [ir, jl, hw, hm,
      mul_le_mul_of_nonneg_left he hm.le, mul_le_mul_of_nonneg_left hq.2 hm.le]

lemma bands_brief {E δ m q w : ℝ} {S : Set ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hm : δ ≤ m)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (h : ∀ t ∈ S, E - t ≤ 32 ∧ Bands m q w (E - t)) :
    Brief S ((128 / δ) * w) := by
  let n := ⌈40 / δ⌉₊
  let c (i : Fin n) := E - m * (i + q : ℝ)
  refine ⟨n, fun i => c i - w, fun i => c i + w,
    fun _ => (sub_le_self _ hw).trans (le_add_of_nonneg_right hw), ?_, ?_⟩
  · intro t ht
    obtain ⟨he, i, hi⟩ := h t ht
    obtain ⟨il, ir⟩ := abs_le.mp hi
    have hil : (i : ℝ) < n := by
      refine lt_of_lt_of_le ((lt_div_iff₀ hd).mpr ?_) (Nat.le_ceil _)
      linarith only [he, il, hw1, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg i),
        mul_nonneg (hd.le.trans hm) hq]
    apply mem_iUnion.mpr
    exact ⟨⟨i, Nat.cast_lt.mp hil⟩, by
      change E - m * (i + q : ℝ) - w ≤ t ∧ t ≤ E - m * (i + q : ℝ) + w
      constructor <;> linarith only [il, ir]⟩
  · have hn : (n : ℝ) ≤ 64 / δ := by
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      rw [div_add_one hd.ne']
      exact div_le_div_of_nonneg_right (by linarith only [hd1]) hd.le
    have e (i) : c i + w - (c i - w) = w + w := by abel
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hn (add_nonneg hw hw)).trans_eq (by ring)

/-- Two different mesh choices. They are too far apart for
corresponding tags to meet, yet too close together for
noncorresponding tags to meet. -/
lemma Bands.miss {d m b s q w x : ℝ}
    (h : Bands m q w x) (h' : Bands (d * (1 + b)) q w x)
    (hd : 0 < d) (hd1 : d ≤ 1) (hm : d ≤ m)
    (hs : m + s ≤ d * (1 + b)) (hb : 0 ≤ b) (hb' : b < d / 256)
    (hw : w < s / 8) (hq : 1 / 3 ≤ q) (hx : x ≤ 32) : False := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  obtain ⟨il, ir⟩ := abs_le.mp hi
  obtain ⟨jl, jr⟩ := abs_le.mp hj
  have hjq := hq.trans (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hjq0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) hjq
  have hs0 : 0 ≤ s := by linarith only [hw, il, ir]
  rcases le_or_gt i j with hij | hij
  · -- Same (or higher) index: drift is at least s / 3.
    linarith only [hw, hs0, ir, jl,
      mul_le_mul_of_nonneg_right hs hjq0,
      mul_le_mul_of_nonneg_left hjq hs0,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (hd.le.trans hm)]
  · -- Drop in index costs at least a whole step; drift over the interval ≤ 64*b < d/4.
    have hw'' : w < d / 8 := by
      linarith only [hd, hb', hw, hs, hm, mul_le_mul_of_nonneg_right hd1 hb]
    have hbound : d * (j + q) ≤ 64 := by
      linarith only [hx, jl, hw'', hd1, mul_nonneg (mul_nonneg hd.le hb) hjq0]
    have he : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    linarith only [hd, il, jr, hb', hw'',
      mul_le_mul_of_nonneg_left hbound hb,
      mul_le_mul_of_nonneg_right hm hjq0,
      hm, mul_le_mul_of_nonneg_left he (hd.le.trans hm)]

/-! ## Budget

`base` is the reference mesh length, `radius` the radius used for
tags, `reach` a coarser radius after exposing ancestors. -/

section
variable [p : Params]

abbrev base (u : PhysicalTransfer.Regime) := u.T ^ (-p.B 610)
abbrev radius (u : PhysicalTransfer.Regime) := u.P 690 ^ (-0.9905 : ℝ)
abbrev reach (u : PhysicalTransfer.Regime) := (256 / base u) * radius u

omit p in
lemma phase_ok (u : Index) : u.phase ∈ Icc (1 / 3) (1 / 2) :=
  PressureLaw.phase_band_raw _ <| calc
    (6 : ℝ) ≤ 2 ^ (3 : ℝ) := by norm_num
    _ ≤ u.T ^ (3 : ℝ) := Real.rpow_le_rpow zero_le_two u.two (by norm_num)
    _ ≤ u.n := Real.rpow_le_rpow_of_exponent_le (by linarith only [u.two])
      (by norm_num [Ex.N])

lemma base_pos (u : PhysicalTransfer.Regime) : 0 < base u := Real.rpow_pos_of_pos u.T_pos _

lemma base_mesh (u : Index) : base u.toRegime ≤ u.mesh :=
  le_mul_of_one_le_right (base_pos _).le
    (le_add_of_nonneg_right (le_min zero_le_one (le_max_left ..)))

lemma base_le (u : PhysicalTransfer.Regime) : base u ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [u.two])
    (neg_nonpos.mpr (p.B_pos _).le)

variable [Separated p]

lemma funds (u : PhysicalTransfer.Regime) :
    0 < base u ∧ base u ≤ 1 ∧ 0 < u.P 690 ∧
    1024 / base u ≤ u.P 690 ^ (0.0001 : ℝ) := by
  refine ⟨base_pos _, base_le _, u.P_pos _, ?_⟩
  calc
    _ ≤ (u.T ^ (10 : ℝ)) / base u := by
      apply div_le_div_of_nonneg_right _ (base_pos _).le
      exact le_trans (by norm_num)
        (Real.rpow_le_rpow zero_le_two u.two (by norm_num))
    _ ≤ _ := by
      rw [base, Regime.P, ← Real.rpow_mul u.T_pos.le, ← Real.rpow_sub u.T_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [u.two]) (by separate)

lemma widths (u : PhysicalTransfer.Regime) :
    2 * radius u ≤ reach u ∧ reach u < base u / 16 := by
  have h := funds u
  constructor <;> pay

variable (u : Index)

lemma padded {t : ℝ} (ht : t ∈ u.padded) :
    u.E - t ≤ 32 ∧ Bands u.mesh u.phase (2 * radius u.toRegime) (u.E - t) := by
  obtain ⟨s, ⟨hs, i, hi⟩, ht⟩ := ht
  have hF : u.F⁻¹ ≤ radius u.toRegime := by
    unfold Index.F
    pay [funds u.toRegime]
  obtain ⟨tl, tr⟩ := abs_le.mp (ht.trans hF)
  constructor
  · have h : -8 ≤ u.start := by
      have hs : 1 ≤ u.e 208 := Real.one_le_rpow (by linarith only [u.two]) (p.S_pos _).le
      unfold Index.start
      linarith only [inv_le_one_of_one_le₀ hs]
    have hw : radius u.toRegime ≤ 1 := by pay [funds u.toRegime]
    linarith only [hs.1, h, u.E_lt_two, tl, hw]
  · refine ⟨i, abs_le.mpr ?_⟩
    obtain ⟨il, ir⟩ := abs_le.mp hi
    change -(radius u.toRegime) ≤ s - (u.E - u.mesh * (i + u.phase)) at il
    change s - (u.E - u.mesh * (i + u.phase)) ≤ radius u.toRegime at ir
    constructor <;> linarith only [tl, tr, il, ir]

/-- Common cost for either lattice (offset phase or zero). -/
lemma brief {S : Set ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ t ∈ S, u.E - t ≤ 32 ∧ Bands u.mesh q (reach u.toRegime) (u.E - t)) :
    Brief S (u.F ^ (-0.99 : ℝ)) := by
  refine (bands_brief (base_pos _) (base_le _) (base_mesh u) hq ?_ ?_ h).mono
    (Subset.rfl) ?_
  all_goals (try unfold Index.F); pay [funds u.toRegime]

/-! ## Copied tags -/

lemma own : Brief u.padded (u.F ^ (-0.99 : ℝ)) := by
  refine brief u (le_trans (by norm_num) (phase_ok u).1) ?_
  intro t ht
  exact ⟨(padded u ht).1, (padded u ht).2.widen (widths _).1⟩

abbrev IntegralRatio := ∃ n : ℕ, u.n = n

variable {u}

omit p [Separated p] in
lemma integral_image (hn : IntegralRatio u) (a i : ℕ) :
    ∃ j : ℕ, Clock.factor u.n (a + 1) * (i + u.phase) = j := by
  obtain ⟨n, h⟩ := hn
  refine ⟨(n ^ 2) ^ a * n * (n * i + ⌊u.n / 2⌋₊), ?_⟩
  push_cast
  rw [← h]
  have hm : u.n * u.phase = ⌊u.n / 2⌋₊ := mul_div_cancel₀ _ u.n_pos.ne'
  rw [Clock.factor, pow_succ, ← hm]
  ring

/-- One lattice for all ancestors. If an ancestor's tag appears
in our window, its dilation had a useful bound since tags don't get
too close to endpoint in their own slots. -/
lemma ancestor (hn : IntegralRatio u) {a : ℕ} {t : ℝ} (ht : u.E - t ≤ 32)
    (h : Clock.dnN u.n (a + 1) t ∈ u.padded) :
    Bands u.mesh 0 (reach u.toRegime) (u.E - t) := by
  have hb := (padded u h).2
  let k := Clock.factor u.n (a + 1)
  have hg : Clock.Good u.n := u.two_n
  have hk : 0 < k := hg.factor_pos _
  have hm := base_mesh u
  have e : u.E - Clock.dnN u.n (a + 1) t = (u.E - t) / k :=
    hg.last_sub_dnN ..
  rw [e] at hb
  obtain ⟨hwr, hr⟩ := widths u.toRegime
  have hl := hb.lower ((base_pos _).trans_le hm) (phase_ok u).1
    (by linarith only [hwr, hr, hm])
  have kbound : k ≤ 128 / base u.toRegime := by
    have hl' : (base u.toRegime / 4) * k ≤ u.E - t :=
      (le_div_iff₀ hk).mp ((div_le_div_of_nonneg_right hm (by norm_num)).trans hl)
    exact (le_div_iff₀ (base_pos _)).mpr (by linarith only [hl', ht])
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := integral_image hn a i
  refine ⟨j, ?_⟩
  calc
    _ = k * |(u.E - t) / k - u.mesh * (i + u.phase)| := by
      have e' : u.E - t - u.mesh * (j + 0) = k * ((u.E - t) / k - u.mesh * (i + u.phase)) := by
        rw [mul_sub, mul_div_cancel₀ _ hk.ne', ← hj, add_zero, mul_left_comm u.mesh]
      rw [e', abs_mul, abs_of_pos hk]
    _ ≤ (128 / base u.toRegime) * (2 * radius u.toRegime) :=
      mul_le_mul kbound hi (abs_nonneg _) (hk.le.trans kbound)
    _ = _ := by rw [reach]; ring

lemma clash (hn : IntegralRatio u) {a : ℕ} {t : ℝ}
    (hs : Clock.dnN u.n (a + 1) t ∈ u.padded) (ht : t ∈ u.padded) : False := by
  obtain ⟨he, hb⟩ := padded u ht
  obtain ⟨hw, hr⟩ := widths u.toRegime
  have hm := base_mesh u
  exact (hb.widen hw).clash (ancestor hn he hs)
    ((base_pos _).trans_le hm) (phase_ok u) (by linarith only [hr, hm])

omit [Separated p] in
lemma to_copy (a : ℕ) {s : ℝ} (hs : s ∈ u.padded) :
    Clock.dnN u.n (a + 1) (Clock.upN u.n (a + 1) s) ∈ u.padded := by
  have hg : Clock.Good u.n := u.two_n
  have e : Clock.dnN u.n (a + 1) (Clock.upN u.n (a + 1) s) = s := hg.dnN_upN ..
  rwa [e]

lemma apart (hn : IntegralRatio u) : Disjoint u.padded u.others := by
  rw [Set.disjoint_left]
  rintro t ht (h | h)
  · obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.mp h
    exact clash hn ht hs
  · obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.mp h
    exact clash hn (to_copy a hs) ht

public theorem windows (hn : ∃ n : ℕ, u.n = n) : u.Windows := by
  have hg : Clock.Good u.n := u.two_n
  refine ⟨apart hn, own _, ?_⟩
  let d := u.F ^ (-0.99 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg u.F_pos.le _
  have hc : Brief (Icc 0 u.E ∩ ⋃ a, Clock.upN u.n (a + 1) '' u.padded) d := by
    apply brief u (show (0 : ℝ) ≤ 0 from le_rfl)
    rintro t ⟨ht, h⟩
    have he : u.E - t ≤ 32 := by linarith only [u.E_lt_two, ht.1]
    obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.mp h
    exact ⟨he, ancestor hn he (to_copy a hs)⟩
  rw [Index.others, inter_union_distrib_left]
  refine (measure_union_le _ _).trans ((add_le_add
    ((measure_mono inter_subset_right).trans ((geometric_copies _ hg).trans (own u).volume))
    hc.volume).trans ?_)
  rw [← ENNReal.ofReal_add hd hd]
  apply ENNReal.ofReal_le_ofReal
  unfold d Index.F
  pay [funds u.toRegime]

end

/-! ## Selection by averaging against any measure

We apply this with `z i` the times (in child units) corresponding
to tags for trial mesh i.
-/

open Experiment

section
variable {q : ℕ} {σ : Measure OpenUnit} [IsFiniteMeasure σ]

lemma pickEnvelope (z : Fin q → Set ℝ) (hm : ∀ j, MeasurableSet (z j))
    (hd : ∀ i j, i ≠ j → Disjoint (z i) (z j)) {H : ℝ}
    (hh : 0 ≤ H) (hq : 0 < q) (h : σ.real univ * H ≤ q) :
    ∃ j, ∃ κ : ℝ → ℝ, Envelope σ κ ∧ ∀ s ∈ z j, H ≤ κ s := by
  let y (j) := (Subtype.val : OpenUnit → ℝ) ⁻¹' z j
  have ym (j) : MeasurableSet (y j) := (hm j).preimage measurable_subtype_coe
  have yd : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin q)) y :=
    fun i _ j _ h => (hd _ _ h).preimage _
  have total : ∑ j, σ.real (y j) ≤ σ.real univ := by
    rw [← measureReal_biUnion_finset yd (fun j _ => ym j) (fun _ _ => measure_ne_top σ _)]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  obtain ⟨j, hj⟩ : ∃ j, σ.real (y j) * H ≤ 1 := by
    by_contra! bad
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    apply h.not_gt
    calc (q : ℝ)
      _ = ∑ _j : Fin q, (1 : ℝ) := by simp
      _ < ∑ j, σ.real (y j) * H :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => bad j)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right total hh
  let κ (s : ℝ) := (z j).indicator (fun _ => H) s + 1
  refine ⟨j, κ, ?_, fun s hs => ?_⟩
  · have hi : Integrable ((y j).indicator (fun _ => H)) σ :=
      (integrable_const H).indicator (ym j)
    refine ⟨fun s => le_add_of_nonneg_left (indicator_nonneg (fun _ _ => hh) s),
      hi.add (integrable_const 1), ?_⟩
    change ∫ s, ((y j).indicator (fun _ => H) s + 1) ∂σ ≤ _
    rw [integral_add hi (integrable_const _), integral_indicator (ym j),
      setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
    exact add_le_add_left hj _
  · unfold κ
    rw [indicator_of_mem hs]
    exact le_add_of_nonneg_right one_pos.le

end

section
variable [p : Params] (u : PhysicalTransfer.Regime)

/-- Try this many candidate meshes. -/
def count := ⌈u.P 690 ^ (0.8 : ℝ)⌉₊

abbrev step := u.P 690 ^ (-0.9 : ℝ)

def trial (i : Fin (count u)) : Index :=
  ⟨u, i * step u⟩

lemma step_pos : 0 < step u := Real.rpow_pos_of_pos (u.P_pos _) _

lemma count_pos : 0 < count u :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (u.P_pos _) _)

variable [Separated p]

lemma bonus_small (i : Fin (count u)) :
    (trial u i).bonus ∈ Ico 0 (base u / 256) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (step_pos _).le, ?_⟩
  have hi : (i : ℝ) < u.P 690 ^ (0.8 : ℝ) := Nat.lt_ceil.mp i.isLt
  change i * step u < _
  pay [funds u, hi, Nat.cast_nonneg (α := ℝ) i.val]

lemma trial_mesh (i : Fin (count u)) :
    (trial u i).mesh = base u * (1 + (trial u i).bonus) := by
  obtain ⟨hl, hr⟩ := bonus_small u i
  rw [Index.mesh, max_eq_right hl, min_eq_right (by linarith only [hr, base_le u])]
  rfl

lemma trial_disjoint {i j : Fin (count u)} (h : i < j) :
    Disjoint (trial u i).tags (trial u j).tags := by
  rw [Set.disjoint_left]
  intro t ht ht'
  obtain ⟨hx, h1⟩ := padded _ ((trial u i).tags_subset_padded ht)
  obtain ⟨_, h2⟩ := padded _ ((trial u j).tags_subset_padded ht')
  rw [trial_mesh] at h2
  obtain ⟨bl, br⟩ := bonus_small u j
  refine h1.miss (s := base u * step u) h2 (base_pos _) (base_le _) (base_mesh (trial u i))
    ?_ bl br ?_ (phase_ok _).1 hx
  · rw [trial_mesh, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (base_pos u).le
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    change 1 + i * step u + step u ≤ 1 + j * step u
    linarith only [mul_le_mul_of_nonneg_right hij (step_pos u).le]
  · change 2 * radius u < _
    pay [funds u]

end

/-- For a given measure on the open child interval (e.g. the sum of
the variation measures of all the tests), arrange for very little
mass to meet the tags. This gives a common envelope `κ` taking
large values for tagged times, but passing the integral test.
Importantly chosen *before* construction of the rig. -/
public theorem exists_bonus [p : Params] [Separated p] (σ : Measure OpenUnit) [IsFiniteMeasure σ] :
    ∀ᶠ u in comap Regime.T atTop, ∃ (bonus : ℝ) (κ : ℝ → ℝ),
      let i : Index := ⟨u, bonus⟩
      Envelope σ κ ∧ ∀ s, Clock.dn u.n s ∈ i.tags → i.F ^ (0.74 : ℝ) ≤ κ s := by
  have he : ∀ᶠ u in comap Regime.T atTop,
      σ.real univ ≤ u.P 690 ^ (0.01 : ℝ) := by
    have e : 0 < p.B 690 * (0.01 : ℝ) := mul_pos (p.B_pos _) (by norm_num)
    have := (tendsto_rpow_atTop e).comp (tendsto_comap (f := Regime.T))
    filter_upwards [this.eventually (eventually_ge_atTop (σ.real univ))] with u hu
    rwa [Regime.P, ← Real.rpow_mul u.T_pos.le]
  filter_upwards [he] with u hu
  let H := (u.P 690 ^ (1.0001 : ℝ)) ^ (0.74 : ℝ)
  have hh : 0 ≤ H := by unfold H; pay [u.P_pos 690]
  have hc : σ.real univ * H ≤ count u := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold H
    pay [funds u, hu, measureReal_nonneg (μ := σ) (s := univ)]
  have hdown : Continuous (Clock.dn u.n) :=
    continuous_const.add (continuous_id.div_const _)
  let z := fun i => Clock.dn u.n ⁻¹' (trial u i).tags
  have hd (i j) (h : i ≠ j) : Disjoint (z i) (z j) := by
    rcases h.lt_or_gt with hij | hij
    · exact (trial_disjoint u hij).preimage _
    · exact (trial_disjoint u hij).symm.preimage _
  obtain ⟨i, κ, hk, hz⟩ := pickEnvelope z
    (fun i => (trial u i).measurableSet_tags.preimage hdown.measurable)
    hd hh (count_pos u) hc
  exact ⟨(trial u i).bonus, κ, hk, hz⟩

/-!
## Covering exceptional times in Col

The tags chosen in the real statements are wide enough to cover
representatives of any active Col time, with room even for a margin.
-/

open scoped FastCol

public theorem shield [Scale] [p : Params] [Separated p]
    {T : RepresentativeSequence ℝ} {t : 𝓡} (ht : Represents T t) (act : PressureLaw.Active t) :
    Ev i, ∀ s ∈ (index i).span, |s - T i| ≤ ((index i).P 999)⁻¹ → s ∈ (index i).tags := by
  obtain ⟨k, ⟨K, hk⟩, h0, hnear⟩ := act.2
  let I i := (K i).natAbs
  have hr : Represents (fun i => (I i : ℝ)) k := by
    simpa [I, abs_of_nonneg h0] using Represents.abs hk
  have hend : Represents (fun i => (index i).E) Slot.last :=
    Hyper.projectsTo_mk.mp StableCascade.Age.projectsTo_last
  have hc : Represents (fun i => (index i).centerTag (I i)) (PressureLaw.center k) :=
    hend.sub (PressureLaw.represents_mesh.mul (hr.add PressureLaw.represents_phase))
  have hp : Represents (fun i => ((index i).P 999)⁻¹) (cpowN (p.B 999))⁻¹ :=
    (represents_cpowN _).inv (cpowN_pos _).ne'
  have hw : Represents (fun i => (index i).P 690 ^ (-0.9905 : ℝ))
      (cpowN (p.B 690 * -0.9905)) :=
    (represents_cpowN _).congr (Eventually.of_forall fun i =>
      Real.rpow_mul (zero_le_two.trans (Scale.two i)) _ _)
  have h : (cpowN (p.B 999))⁻¹ + |t - PressureLaw.center k| <
      cpowN (p.B 690 * -0.9905) := by
    by_contra! h
    have ha := norm_abs_eq_norm (t - PressureLaw.center k)
    trop [norm_mono (cpowN_pos _).le h, ha, hnear]
  filter_upwards [(hp.add (ht.sub hc).abs).lt hw h] with i hi s hs hclose
  refine ⟨hs, I i, (abs_sub_le _ (T i) _).trans ?_⟩
  exact (add_le_add_left hclose _).trans hi.le

end PressureFeedback.LocalControl.Tags

end

end OAI.MathematicalPhysics.NavierStokes
