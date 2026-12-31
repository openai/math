module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slow growth estimates, pointwise and in mean square

Closure properties for the bootstrap. In particular, `SlowSq` is preserved by
multiplication with a function which is `SlowOn` for each positive margin.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff

section Slice
variable (R : Region) (b : Band) {r s t : ℝ} {n : ℕ}

theorem Region.isOpen_target (t : ℝ) : IsOpen (R.target t) :=
  (isOpen_lt (continuous_apply _) continuous_const).inter
    (isOpen_lt continuous_const R.smooth.continuous)

private theorem slice_bounded :
    ∃ K : Set (V 3), IsCompact K ∧ ∀ r : ℝ, 0 ≤ r → ∀ t, R.slice r t ⊆ K := by
  obtain ⟨C, hC⟩ := R.bounded
  refine ⟨_, isCompact_closedBall (0 : V 3) C, fun r hr t z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sp_tx t z]
  exact hC _ (hr.trans hz)

private theorem tx_cont (t : ℝ) : Continuous (tx t : V 3 → V 4) :=
  (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)

theorem Region.slice_compact (hr : 0 ≤ r) (t : ℝ) : IsCompact (R.slice r t) := by
  obtain ⟨K, hK, sub⟩ := slice_bounded R
  exact hK.of_isClosed_subset
    (isClosed_le continuous_const (R.smooth.continuous.comp (tx_cont t))) (sub r hr t)

theorem Region.slice_vol_le :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → ∀ t, volume.real (R.slice r t) ≤ C := by
  obtain ⟨K, hK, sub⟩ := slice_bounded R
  refine ⟨volume.real K + 1, add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one,
    fun r hr t => ?_⟩
  exact (measureReal_mono (sub r hr t) hK.measure_lt_top.ne).trans
    (le_add_of_nonneg_right zero_le_one)

variable {R}

theorem Band.zone_anti (h : r ≤ s) (n : ℕ) :
    b.zone R s n ⊆ b.zone R r n :=
  fun _ hx => ⟨hx.1, h.trans hx.2⟩

variable {b}

theorem Band.tx_mem {z : V 3} (hr : 0 ≤ r) (ht : t ∈ b.times n) (hz : z ∈ R.slice r t) :
    tx t z ∈ b.zone R 0 n :=
  ⟨ht, hr.trans hz⟩

theorem slice_cont {f : V 4 → ℝ}
    (hf : ∀ x ∈ b.zone R 0 n, ContinuousAt f x)
    (hr : 0 ≤ r) (ht : t ∈ b.times n) :
    ContinuousOn (fun z => f (tx t z)) (R.slice r t) :=
  fun _ hz =>
    ((hf _ (Band.tx_mem hr ht hz)).comp (tx_cont t).continuousAt).continuousWithinAt

end Slice

variable {d d' : ℕ → Set (V 4)} {f g : ℕ → V 4 → ℝ}

theorem slowOn_iff : SlowOn d f ↔
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n, ∀ x ∈ d n, |f n x| ≤ C * Real.exp (ε * |x 0|) := by
  rw [SlowOn, slow_principal_iff]
  simp only [Prod.forall, mem_ofPred_eq, Real.norm_eq_abs]

namespace SlowOn

theorem const (c : ℝ) : SlowOn d (fun _ _ => c) := slow_const c

theorem mono (h : SlowOn d f) (sub : ∀ n, d' n ⊆ d n) : SlowOn d' f :=
  Slow.mono h (principal_mono.mpr fun _ hp => sub _ hp)

theorem of_le (hg : SlowOn d g) (h : ∀ n, ∀ x ∈ d n, |f n x| ≤ g n x) : SlowOn d f :=
  Slow.of_le_real hg (eventually_principal.mpr fun _ hp => h _ _ hp)

theorem add (hf : SlowOn d f) (hg : SlowOn d g) : SlowOn d (fun n x => f n x + g n x) :=
  Slow.add hf hg

theorem mul (hf : SlowOn d f) (hg : SlowOn d g) : SlowOn d (fun n x => f n x * g n x) :=
  Slow.mul hf hg

theorem pow (hf : SlowOn d f) (k : ℕ) : SlowOn d (fun n x => f n x ^ k) :=
  Slow.pow hf k

/-- A global slow envelope, depending only on time. -/
theorem envelope (hf : SlowOn d f) :
    ∃ w : ℝ → ℝ, Slow ⊤ id w ∧ ∀ n, ∀ x ∈ d n, |f n x| ≤ w (x 0) := by
  let s (t : ℝ) := insert 0 {y | ∃ n, ∃ x ∈ d n, x 0 = t ∧ y = |f n x|}
  have zero (t : ℝ) : 0 ∈ s t := Or.inl rfl
  have bnd (ε : ℝ) (he : 0 < ε) :
      ∃ C, ∀ t, ∀ y ∈ s t, y ≤ C * Real.exp (ε * |t|) := by
    obtain ⟨C, hC, h⟩ := slowOn_iff.mp hf ε he
    refine ⟨C, ?_⟩
    rintro t y (rfl | ⟨n, x, hx, rfl, rfl⟩)
    · exact mul_nonneg hC.le (Real.exp_nonneg _)
    · exact h _ _ hx
  have bd (t : ℝ) : BddAbove (s t) := by
    obtain ⟨C, h⟩ := bnd 1 zero_lt_one
    exact ⟨_, fun y => h t y⟩
  refine ⟨fun t => sSup (s t), slow_iff.mpr fun ε he => ?_, fun n x hx =>
    le_csSup (bd _) (Or.inr ⟨n, x, hx, rfl, rfl⟩)⟩
  obtain ⟨C, h⟩ := bnd ε he
  refine ⟨C, Eventually.of_forall fun t => ?_⟩
  rw [Real.norm_of_nonneg (le_csSup (bd t) (zero t))]
  exact csSup_le ⟨_, zero t⟩ (h t)

end SlowOn

theorem slowSq_iff {b : Band} {R : Region}
    (hf : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x) :
    SlowSq b R f ↔
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n, ∀ t ∈ b.times n,
        (∫ z in R.slice r t, f n (tx t z) ^ 2) ≤ C * Real.exp (ε * |t|) := by
  constructor
  · intro h r hr ε he
    obtain ⟨C, hC, bound⟩ := slow_principal_iff.mp (h.slow r hr) ε he
    exact ⟨C, hC, fun n t ht => (le_abs_self _).trans (bound (n, t) ht)⟩
  · intro h
    refine ⟨hf, fun r hr => slow_principal_iff.mpr fun ε he => ?_⟩
    obtain ⟨C, hC, bound⟩ := h r hr ε he
    refine ⟨C, hC, fun _ ht => ?_⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact bound _ _ ht

namespace SlowSq

variable {b : Band} {R : Region} {r : ℝ}

theorem integrable (hf : SlowSq b R f) (hr : 0 ≤ r)
    {n : ℕ} {t : ℝ} (ht : t ∈ b.times n) :
    IntegrableOn (fun z => f n (tx t z) ^ 2) (R.slice r t) :=
  ((slice_cont (hf.cont n) hr ht).pow 2).integrableOn_compact (R.slice_compact hr t)

-- Domination of the squared L² norm by any slow time profile.

private theorem compare (hf : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x)
    (hr : 0 < r) {w : ℕ × ℝ → ℝ}
    (hw : Slow (principal {p | p.2 ∈ b.times p.1}) Prod.snd w)
    (h : ∀ n, ∀ t ∈ b.times n,
      IntegrableOn (fun z => f n (tx t z) ^ 2) (R.slice r t) →
      ∫ z in R.slice r t, f n (tx t z) ^ 2 ≤ w (n, t)) :
    Slow (principal {p : ℕ × ℝ | p.2 ∈ b.times p.1}) Prod.snd
      (fun p => ∫ z in R.slice r p.2, f p.1 (tx p.2 z) ^ 2) := by
  refine hw.of_le_real (eventually_principal.mpr ?_)
  rintro ⟨n, t⟩ (ht : t ∈ b.times n)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact h n t ht (((slice_cont (hf n) hr.le ht).pow 2).integrableOn_compact
    (R.slice_compact hr.le t))

theorem const (c : ℝ) : SlowSq b R (fun _ _ => c) where
  cont _ _ _ := continuousAt_const
  slow _ hr := by
    obtain ⟨C, -, h⟩ := R.slice_vol_le
    refine compare (fun _ _ _ => continuousAt_const) hr (slow_const (C * c ^ 2))
      (fun _ t _ _ => ?_)
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h _ hr.le t) (sq_nonneg _)

theorem of_le (hg : SlowSq b R g)
    (hf : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x)
    (h : ∀ n, ∀ x ∈ b.zone R 0 n, |f n x| ≤ g n x) :
    SlowSq b R f := by
  refine ⟨hf, fun _ hr => compare hf hr (hg.slow _ hr) (fun n t ht hi => ?_)⟩
  exact setIntegral_mono_on hi (hg.integrable hr.le ht)
    (R.slice_compact hr.le t).measurableSet fun _ hz =>
      sq_le_sq.mpr ((h n _ (Band.tx_mem hr.le ht hz)).trans (le_abs_self _))

theorem add (hf : SlowSq b R f) (hg : SlowSq b R g) :
    SlowSq b R (fun n x => f n x + g n x) := by
  have hc : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (fun y => f n y + g n y) x :=
    fun _ _ hx => (hf.cont _ _ hx).add (hg.cont _ _ hx)
  refine ⟨hc, fun r hr => compare hc hr
    ((slow_const 2).mul ((hf.slow r hr).add (hg.slow r hr))) (fun n t ht hi => ?_)⟩
  have fi := hf.integrable hr.le ht
  have gi := hg.integrable hr.le ht
  dsimp only
  rw [← integral_add fi gi, ← integral_const_mul]
  exact integral_mono hi ((fi.add gi).const_mul _) (fun _ => add_sq_le)

/-- A slow pointwise factor preserves slow L². -/
theorem mul (hg : SlowSq b R g)
    (hf : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x)
    (hs : ∀ r : ℝ, 0 < r → SlowOn (b.zone R r) f) :
    SlowSq b R (fun n x => f n x * g n x) := by
  have hc : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (fun y => f n y * g n y) x :=
    fun _ _ hx => (hf _ _ hx).mul (hg.cont _ _ hx)
  refine ⟨hc, fun r hr => ?_⟩
  obtain ⟨w, hw, bound⟩ := ((hs r hr).pow 2).envelope
  refine compare hc hr ((hw.comp (r := Prod.snd) le_top).mul (hg.slow r hr))
    (fun n t ht hi => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_mono_on hi ((hg.integrable hr.le ht).const_mul _)
    (R.slice_compact hr.le t).measurableSet (fun z hz => ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bound n (tx t z) ⟨ht, hz⟩))
    (sq_nonneg _)

theorem const_mul (c : ℝ) (hg : SlowSq b R g) :
    SlowSq b R (fun n x => c * g n x) :=
  hg.mul (fun _ _ _ => continuousAt_const) (fun _ _ => SlowOn.const c)

theorem of_slowOn (hf : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x)
    (hs : SlowOn (b.zone R 0) f) :
    SlowSq b R f := by
  simpa only [mul_one] using
    (const 1).mul hf (fun _ hr => hs.mono (b.zone_anti hr.le))

end SlowSq

/-- Cutoff for the current estimate and Sobolev step. -/
theorem exists_transition {a b : ℝ} (h : a < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ x ≤ a, φ x = 0) ∧ (∀ x ≥ b, φ x = 1) ∧
      (∀ x, φ x ∈ Icc 0 1) := by
  have hp := sub_pos.mpr h
  refine ⟨fun x => Real.smoothTransition ((x - a) / (b - a)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)
  · exact fun _ _ hxy => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hp.le)
  · exact fun _ hx => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)
  · exact fun _ hx => Real.smoothTransition.one_of_one_le
      ((one_le_div hp).mpr (sub_le_sub_right hx _))
  · exact fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
