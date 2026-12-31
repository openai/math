module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Backdrop
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Comparing two calibrations on a horizontal category

The key inequality: if slope of `X` in model 1 at time `s` is below
its slope in model 2 at time `u`, and `g` is a calibrator from model 1
with lower depth at least `s`, then `g` is still full-depth at least
`u` in model 2. Indeed the common point value of the probe against
`X` is squeezed; amplify via tensor powers.

Also an elementary area counting lemma.
-/

noncomputable section
public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Filter Topology

namespace Area

open Finset

/-- Two tables of cumulative payments past a scale-bead `t`.
The row costs (cumulative to T) are about at most t. At crossing,
the two increments sum to at least a full increment. -/
structure Tables (T ε : ℝ) (f g : ℝ → ℝ → ℝ) : Prop where
  costF : ∀ t, 0 < t → f t T - f t 0 ≤ t + ε
  costG : ∀ t, 0 < t → g t T - g t 0 ≤ t + ε
  cross : ∀ h, 0 < h → ∀ t u, h ≤ t → h ≤ u →
    h ≤ (f t u - f t (u-h)) + (g u t - g u (t-h))

private theorem cost (T h : ℝ) (n : ℕ) :
    2 * ∑ i ∈ range n, (T - i*h+h) = n*(2*T - n*h + 3*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem balance {T h : ℝ} (hh : 0 < h) (n : ℕ) (hn : (n:ℝ)*h = T)
    {f g} (tab : Tables T h f g) :
    ∑ i ∈ range n, (let t := T - i*h; t+h - (f t T - f t 0)) ≤ 3*T := by
  let t (i : ℕ) := T - i*h
  have hi (i) (hi : i ∈ range n) : h ≤ t i := by
    unfold t
    have hz : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
    nlinarith
  have teles (a : ℝ → ℝ) :
      ∑ i ∈ range n, (a (t i) - a (t i - h)) = a T - a 0 := by
    simp_rw [show ∀ i, t i - h = t (i+1) by intro; unfold t; push_cast; ring]
    simpa [t, hn] using sum_range_sub' (fun i => a (t i)) n
  have lower := Finset.sum_le_sum (s := range n) (fun i hi' =>
    Finset.sum_le_sum (s := range n) (fun j hj =>
      tab.cross h hh (t i) (t j) (hi i hi') (hi j hj)))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hn, teles] at lower
  rw [sum_comm] at lower
  simp only [teles] at lower
  have upper := sum_le_sum (s := range n) (fun i hi' => tab.costG (t i) (hh.trans_le (hi i hi')))
  have eq : 2 * ∑ i ∈ range n, (t i+h) = n*(2*T - n*h + 3*h) := cost T h n
  rw [hn] at eq
  change ∑ i ∈ range n, (t i+h - (f (t i) T - f (t i) 0)) ≤ 3*T
  rw [Finset.sum_sub_distrib]
  linarith

/-- No margin of missing payment in one model throughout any late band
of scales. (Summing on a grid, the square-area lower bound consumes the
sum of two triangle-area budgets.) -/
theorem no_surplus {s T c : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hex : ∀ ε > 0, ∃ f g, Tables T ε f g ∧
      ∀ t, s < t → f t T - f t 0 ≤ t + ε - c) :
    c ≤ 0 := by
  by_contra! hc
  have hT := hs.trans_lt hsT
  obtain ⟨k,hk⟩ := exists_nat_gt (3*T / c)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (k:ℝ) (k*T / (T-s)))
  obtain ⟨hkn,hs'⟩ := max_lt_iff.mp hn
  let h := T / n
  have hn' : (0:ℝ) < n := (Nat.cast_nonneg _).trans_lt hkn
  have hh : 0 < h := div_pos hT hn'
  have ht : (n:ℝ)*h = T := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨f,g,tab,hf⟩ := hex h hh
  apply ((div_lt_iff₀ hc).mp hk).not_ge
  refine le_trans ?_ (balance hh n ht tab)
  rw [← nsmul_eq_mul, ← card_range k, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show k ≤ n by exact_mod_cast hkn.le)) ?_)
  · refine sum_le_sum (fun i hi => ?_)
    have hik : (i:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
    have htk : k * h < T-s := by
      unfold h
      rw [← mul_div_assoc, div_lt_iff₀ hn', mul_comm (T-s)]
      exact (div_lt_iff₀ (sub_pos.mpr hsT)).mp hs'
    have hs'' : s < T - i*h := by nlinarith
    exact le_sub_comm.mpr (hf _ hs'')
  · intro i hi _
    have hin : (i:ℝ) < n := by exact_mod_cast mem_range.mp hi
    exact sub_nonneg.mpr (tab.costF _ (by nlinarith))

end Area
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Area

open ArithmeticIntersections Arith MeasureTheory Set Filter Topology

variable (R S : Arith) [SlopeTensor S] {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (w : ℝ)

/-- Model of window lengths with continuous readings on a test space X.
Two models have the same initial points if their slopes at 0 agree.
We require arbitrarily tight gauges and the average degree budget. -/
structure Model where
  i : Backdrop R S
  v : S.Place
  e : X → v.Eval
  cont (Y : R.C) (t) : Continuous fun x => (e x).trace (i.c Y) t
  tight : ∀ s t : ℝ, 0 < s → s < t → ∃ g : Gauge R,
    (∀ x, i.Covers g (e x) s) ∧ R.deg g.U.quot / w ≤ t * g.B.rank
  budget (g : Gauge R) (t) :
    ∫ x, (e x).trace (i.c g.U.quot) t ∂μ ≤ R.deg g.U.quot / w

variable {R S μ w} {S' : Arith} [SlopeTensor S']
    (M : Model R S μ w) (N : Model R S' μ w)

@[expose] def SamePoints : Prop :=
  ∀ x Y, (N.e x).slope (N.i.c Y) 0 = (M.e x).slope (M.i.c Y) 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Area
end

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Area
open ArithmeticIntersections Arith MeasureTheory Set Filter Topology

variable {R S S' : Arith} [SlopeTensor S] [SlopeTensor S'] {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {w : ℝ}
    (M : Model R S μ w) (N : Model R S' μ w)

namespace Model

def invest (g : Gauge R) (t : ℝ) (x : X) :=
  (M.e x).trace (M.i.c g.U.quot) t / g.B.rank

def mean (g : Gauge R) (t : ℝ) := ∫ x, M.invest g t x ∂μ

@[simp] theorem mean_zero (g : Gauge R) : M.mean g 0 = 0 := by
  simp only [mean, invest]
  simp_rw [Place.Eval.trace_of_nonpos _ _ le_rfl, zero_div]
  simp

theorem mean_le (g : Gauge R) {b : ℝ} (hb : R.deg g.U.quot / w ≤ b * g.B.rank) (t : ℝ) :
    M.mean g t ≤ b := by
  unfold mean invest
  rw [integral_div, div_le_iff₀ g.pos]
  exact (M.budget _ _).trans hb

theorem mono (g : Gauge R) (x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    M.invest g s x ≤ M.invest g t x := by
  refine div_le_div_of_nonneg_right ?_ g.pos.le
  exact sub_nonneg.mp ((mul_nonneg ((M.e x).slope_nonneg ..) (sub_nonneg.mpr hst)).trans
    ((M.e x).trace_sub_bounds _ hs hst).1)

theorem full (g : Gauge R) (x) {s t : ℝ} (hs : 0 ≤ s)
    (h : g.B.rank * t ≤ (M.e x).trace (M.i.c g.U.quot) t) :
    t - s ≤ M.invest g t x - M.invest g s x := by
  apply sub_le_sub
  · rw [invest, le_div_iff₀' g.pos]
    exact h
  · rw [invest, div_le_iff₀' g.pos]
    exact ((M.e x).trace_bounds _ hs).2.trans (mul_le_mul_of_nonneg_right
      (Backdrop.gauge_slope_le M.i ..) hs)

variable [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]

theorem integrable (g : Gauge R) (t) : Integrable (M.invest g t) μ :=
  ((M.cont _ _).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cross_mean (h : SamePoints M N)
    (g k : Gauge R) (δ : ℝ) (hd : 0 < δ)
    {s u a : ℝ} (hs : δ ≤ s) (hu : δ ≤ u) (hua : u < a)
    (hg : ∀ x, M.i.Covers g (M.e x) s) (hk : ∀ x, N.i.Covers k (N.e x) a) :
    δ ≤ (N.mean g u - N.mean g (u-δ)) + (M.mean k s - M.mean k (s-δ)) := by
  unfold mean
  rw [← integral_sub (N.integrable ..) (N.integrable ..),
      ← integral_sub (M.integrable ..) (M.integrable ..)]
  have h1 := (N.integrable g u).sub (N.integrable g (u-δ))
  have h2 := (M.integrable k s).sub (M.integrable k (s-δ))
  refine le_trans ?_ (integral_add h1 h2).le
  refine le_trans (show δ ≤ ∫ _ : X, δ ∂μ by simp) (integral_mono (integrable_const δ) (h1.add h2) ?_)
  intro x
  dsimp only [Pi.add_apply, Pi.sub_apply]
  have hng := N.mono g x (sub_nonneg.mpr hu) (sub_le_self _ hd.le)
  have hmk := M.mono k x (sub_nonneg.mpr hs) (sub_le_self _ hd.le)
  rcases Backdrop.cross_full M.i N.i (h x) (hg x) (hd.le.trans hs) (hd.le.trans hu) (hk x) hua
    with h'|h'
  · linarith [N.full g x (sub_nonneg.mpr hu) h']
  · linarith [M.full k x (sub_nonneg.mpr hs) h']

theorem no_lag (h : SamePoints M N) (Y : R.C) {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u)
    {A : Set X} (hA : MeasurableSet A)
    (hx : ∀ x ∈ A, (M.e x).slope (M.i.c Y) s < (N.e x).slope (N.i.c Y) u) :
    μ A = 0 := by
  obtain ⟨T,hsT,hTu⟩ := exists_between hsu
  by_contra! hpos
  have : 0 < μ.real A * (u-T) := mul_pos (ENNReal.toReal_pos hpos (by finiteness)) (sub_pos.mpr hTu)
  refine this.not_ge (no_surplus hs hsT (fun ε hε => ?_))
  let : Nonempty (Gauge R) := ((M.tight 1 2 (by norm_num) (by norm_num)).nonempty)
  choose! g hg bg using fun (t : ℝ) (ht : 0 < t) => M.tight t (t+ε) ht (by linarith)
  choose! k hk bk using fun (t : ℝ) (ht : 0 < t) =>
    N.tight (t+ε/2) (t+ε) (by linarith) (by linarith)
  refine ⟨fun t => N.mean (g t), fun t => M.mean (k t),
    ⟨?_,?_,?_⟩, ?_⟩
  · intro t ht
    simpa using N.mean_le (g t) (bg t ht) T
  · intro t ht
    simpa using M.mean_le (k t) (bk t ht) T
  · intro d hd t v ht hv
    exact M.cross_mean N h _ _ d hd ht hv (by linarith)
      (hg t (hd.trans_le ht)) (hk v (hd.trans_le hv))
  · intro t ht
    simp only [mean_zero, sub_zero]
    have ht' := hs.trans_lt ht
    refine le_sub_comm.mp (le_trans ?_ (sub_le_sub_right (N.mean_le (g t) (bg t ht') u) _))
    unfold mean
    rw [← integral_sub (N.integrable ..) (N.integrable ..), ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator hA]
    apply integral_mono ((integrable_const _).indicator hA)
      ((N.integrable ..).sub (N.integrable ..))
    intro x
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha]
      exact N.full _ x (hs.trans hsT.le) (Backdrop.trace_full_of_lag M.i N.i (h x)
        (hg t ht' x) ht'.le (hs.trans hsu.le)
        (lt_of_le_of_lt ((M.e x).slope_anti _ ht.le) (hx x ha)))
    · rw [indicator_of_notMem ha]
      exact sub_nonneg.mpr (N.mono _ _ (hs.trans hsT.le) hTu.le)

variable [μ.IsOpenPosMeasure]

theorem slope_le (h : SamePoints M N) (Y : R.C) {s} (hs : 0 ≤ s) (x : X) :
    (N.e x).slope (N.i.c Y) s ≤ (M.e x).slope (M.i.c Y) s := by
  refine le_of_tendsto ((N.e x).slope_right _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
  by_contra! hx
  let d := (u-s)/3
  have ha : s < s+d := by unfold d; linarith
  have hb : s+d < u-d := by unfold d; linarith
  have hc : u-d < u := by linarith
  let A := {z | (M.e z).trace (M.i.c Y) (s+d) - (M.e z).trace (M.i.c Y) s <
                (N.e z).trace (N.i.c Y) u - (N.e z).trace (N.i.c Y) (u-d)}
  have hA : IsOpen A :=
    isOpen_lt ((M.cont ..).sub (M.cont ..)) ((N.cont ..).sub (N.cont ..))
  have ba z := (M.e z).trace_sub_bounds (M.i.c Y) hs ha.le
  have bc z := (N.e z).trace_sub_bounds (N.i.c Y) (hs.trans (ha.trans hb).le) hc.le
  rw [show s+d-s = d by ring] at ba
  rw [show u-(u-d)=d by ring] at bc
  have hd : 0 < d := by linarith
  have hz : x ∈ A :=
    (ba x).2.trans_lt ((mul_lt_mul_of_pos_right hx hd).trans_le (bc x).1)
  exact (hA.measure_pos μ ⟨x,hz⟩).ne'
    (M.no_lag N h Y (hs.trans ha.le) hb hA.measurableSet (fun z hz =>
      lt_of_mul_lt_mul_right (lt_of_le_of_lt (ba z).1
        (lt_of_lt_of_le hz (bc z).2)) hd.le))

public theorem trace_eq (h : SamePoints M N) (Y : R.C) (x : X) (t : ℝ) :
    (N.e x).trace (N.i.c Y) t = (M.e x).trace (M.i.c Y) t := by
  rw [← (N.e x).integral_slope, ← (M.e x).integral_slope]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ hs =>
    le_antisymm (M.slope_le N h Y hs.1.le x)
      (N.slope_le M (fun x Y => (h x Y).symm) Y hs.1.le x))

end Model
end OAI.NumberTheory.Langlands.FundamentalCurve.Area
