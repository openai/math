module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.ScoreSpace
import Mathlib.MeasureTheory.Function.Floor
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Extending cut-increment tests through regular flags

Use integrals of closed-level cuts over increasing finite windows.
Bounded grid energies give the Cauchy property; an auxiliary Hölder
estimate controls each window separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Filter Topology Set _root_.MeasureTheory

variable {L H : Type} [CompleteLattice L] [Ranked L]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Improper Bochner integral window; assumes d vanishes at bottom. -/
def window (d : L → H) (a b : ℝ) (x : Score2 L) :=
  a • d ⊤ + ∫ t in a..b, d (x.ge t)

/-- Layer extension at regular flags; the limit exists there. -/
def layer (d : L → H) (x : Score2 L) :=
  limUnder atTop (fun b => window d (-b) b x)

/-- Energy of the increments on a finite chain. -/
def pathEnergy (d : L → H) {m : ℕ} (C : FlagChain L m) :=
  ∑ i, ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i


def cuts (x : Score2 L) : Set L := insert ⊥ (insert ⊤ (range x.ge ∪ range x.gt))

@[simp] lemma bot_mem_cuts (x : Score2 L) : ⊥ ∈ cuts x := mem_insert _ _
@[simp] lemma top_mem_cuts (x : Score2 L) : ⊤ ∈ cuts x := Or.inr (mem_insert _ _)
lemma ge_mem_cuts (x : Score2 L) (t) : x.ge t ∈ cuts x :=
  Or.inr (Or.inr (Or.inl (mem_range_self t)))

/-- Hypothesis on any collection of flags; in practice a slope ball. -/
structure LayerBound (d : L → H) (S : Set (Score2 L)) (K : ℝ) : Prop where
  bot : d ⊥ = 0
  nonneg : 0 ≤ K
  holder {x y A B} : x ∈ S → y ∈ S → A ∈ cuts x → B ∈ cuts y →
    dist (d A) (d B) ≤ K * √(rdist A B)
  energy {x} : x ∈ S → ∀ {m} (C : FlagChain L m),
    range C.cut ⊆ cuts x → pathEnergy d C ≤ K^2


private lemma strong_left {X : Type} [PseudoMetricSpace X] (f : ℝ → X)
    (h : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t))) : StronglyMeasurable f := by
  let F (n t : ℝ) := ((⌈t * n⌉ : ℤ) - 1 : ℝ) / n
  apply stronglyMeasurable_of_tendsto atTop (f := fun n t => f (F n t))
  · intro n
    exact (StronglyMeasurable.of_discrete (f := fun z : ℤ => f ((z - 1 : ℝ) / n))).comp_measurable
      (measurable_id.mul_const n).ceil
  apply tendsto_pi_nhds.mpr
  intro t
  refine (h t).comp (f := fun n => F n t) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ?_,?_⟩
  · refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (1 / (t-b))] with n hn h
      exact (lt_div_iff₀ hn).mpr (by linarith only [
        (div_lt_iff₀ (sub_pos.mpr hb)).mp h, Int.le_ceil (t*n)])
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact lt_trans ((div_lt_iff₀ hn).mpr (by linarith only [Int.ceil_lt_add_one (t*n)])) hb
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_lt_iff₀ hn).mpr (by linarith only [Int.ceil_lt_add_one (t*n)])


namespace LayerBound

variable [CutOK L] {d : L → H} {S : Set (Score2 L)} {K : ℝ}

omit [NormedSpace ℝ H] in
lemma integrable (h : LayerBound d S K) {x} (hx : x ∈ S) (a b) :
    IntervalIntegrable (fun t => d (x.ge t)) volume a b := by
  let := Ranked.metricSpace L
  apply intervalIntegrable_iff.mpr
  unfold uIoc
  refine Integrable.of_bound ((strong_left _ ?_).aestronglyMeasurable)
    (K * √(rk (⊤ : L))) (Eventually.of_forall fun t => ?_)
  · intro t
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hd := tendsto_iff_dist_tendsto_zero.mp (x.tendsto_ge_left t)
    have hk := (tendsto_const_nhds (x := K)).mul hd.sqrt
    rw [Real.sqrt_zero, mul_zero] at hk
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun _ => h.holder hx hx (ge_mem_cuts ..) (ge_mem_cuts ..)) hk
  · rw [← dist_zero_left, ← h.bot]
    refine (h.holder hx hx (bot_mem_cuts x) (ge_mem_cuts x t)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) h.nonneg)
    rw [rdist_of_le bot_le, rk_bot, sub_zero]
    exact rk_mono le_top

private lemma d1 (x y : Score2 L) :
    Integrable (fun t => rdist (x.ge t) (y.ge t)) ∧
    (∫ t, rdist (x.ge t) (y.ge t)) ≤ √(rk (⊤ : L)) * dist x y := by
  refine ⟨Score.integrable_rdist_ge x.l2.l1 y.l2.l1, ?_⟩
  rw [← Score.d1_eq_integral]
  exact Score.d1_le_sqrt_mul_d2 x.l2 y.l2

private lemma modulus (h : LayerBound d S K) {a b} (hab : a ≤ b)
    {x y} (hx : x ∈ S) (hy : y ∈ S) :
    dist (window d a b x) (window d a b y) ≤
      (b - a + K^2 * √(rk (⊤ : L))) * √(dist x y) := by
  by_cases e : x = y
  · simp [e]
  let D := √(dist x y)
  let r t := rdist (x.ge t) (y.ge t)
  let f t := d (x.ge t) - d (y.ge t)
  obtain ⟨ir,hr⟩ := d1 x y
  have i : IntervalIntegrable (fun t => ‖f t‖) volume a b :=
    ((h.integrable hx ..).sub (h.integrable hy ..)).norm
  have j : IntervalIntegrable r volume a b := ir.intervalIntegrable
  have hD : 0 < D := Real.sqrt_pos.mpr (dist_pos.mpr e)
  have eD : D^2 = dist x y := Real.sq_sqrt dist_nonneg
  apply le_of_mul_le_mul_left _ hD
  unfold window
  rw [dist_add_left, dist_eq_norm,
    ← intervalIntegral.integral_sub (h.integrable hx ..) (h.integrable hy ..)]
  calc
    _ ≤ D * ∫ t in a..b, ‖f t‖ := mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm hab) hD.le
    _ ≤ ∫ t in a..b, D^2 + K^2 * r t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hab (i.const_mul _)
          (intervalIntegrable_const.add (j.const_mul _))
        intro t _
        have w : ‖f t‖ ≤ K * √(r t) := by
          unfold f
          rw [← dist_eq_norm]
          exact h.holder hx hy (ge_mem_cuts ..) (ge_mem_cuts ..)
        refine (mul_le_mul_of_nonneg_left w hD.le).trans ?_
        have u : K^2 * r t = (K * √(r t))^2 := by
          rw [mul_pow, Real.sq_sqrt (rdist_nonneg ..)]
        rw [u]
        nlinarith only [sq_nonneg (D - K * √(r t)), sq_nonneg D, sq_nonneg (K * √(r t))]
    _ ≤ (b-a) * D^2 + K^2 * (√(rk (⊤ : L)) * dist x y) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (j.const_mul _),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ hr) (sq_nonneg K))
        exact setIntegral_le_integral ir (Eventually.of_forall fun t => rdist_nonneg ..)
    _ = D * ((b-a + K^2 * √(rk (⊤ : L))) * D) := by rw [← eD]; ring

lemma window_continuous (h : LayerBound d S K) {a b} (hab : a ≤ b) :
    ContinuousOn (window d a b) S := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hi : Tendsto (fun y => dist y x) (𝓝[S] x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (continuous_id.continuousWithinAt)
  have r := (tendsto_const_nhds (x := b-a + K^2 * √(rk (⊤ : L)))).mul hi.sqrt
  rw [Real.sqrt_zero, mul_zero] at r
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun y hy => h.modulus hab hy hx) r

end LayerBound

variable [CompleteSpace H]

section Chain
variable {m : ℕ} (C : FlagChain L m) {d : L → H}

omit [NormedSpace ℝ H] [CompleteSpace H] in
private lemma partial_sum (g : Fin (m+1) → H) (k : Fin (m+1)) :
    ∑ i : Fin m, (if i.succ ≤ k then g i.succ - g i.castSucc else 0) = g k - g 0 := by
  have e := FlagChain.sum_sub_succ (fun i => g (min i k))
  rw [min_eq_right (Fin.le_last k), min_eq_left (Fin.zero_le k)] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h => rw [min_eq_left h, min_eq_left (Fin.castSucc_lt_succ.le.trans h)]
  next h =>
    have h' : k ≤ i.castSucc := Nat.le_of_lt_succ (not_le.mp h)
    rw [min_eq_right (not_le.mp h).le, min_eq_right h', sub_self]


variable [CutOK L]

lemma window_point {a b} (hab : a ≤ b) {s : Fin m → ℝ} (hs : Antitone s) (hd : d ⊥ = 0) :
    window d a b (C.point s) =
      ∑ i, (max a (min b (s i))) • (d (C.hi i) - d (C.lo i)) := by
  have e : (fun t => d ((C.point s).ge t)) =
      fun t => ∑ i, (Iic (s i)).indicator (fun _ => d (C.hi i) - d (C.lo i)) t := by
    ext t
    let p i := t ≤ s i
    have hp : Antitone p := fun _ _ h h' => h'.trans (hs h)
    have h := partial_sum (fun j => d (C.cut j)) (FlagChain.index p)
    simp only [C.cut_zero, hd, sub_zero, FlagChain.succ_le_index_iff hp] at h
    rw [C.ge_point, ← h]
    exact Finset.sum_congr rfl fun i _ => by simp [indicator, p, FlagChain.lo, FlagChain.hi]
  have et := C.sum_sub d
  rw [hd, sub_zero] at et
  unfold window
  rw [intervalIntegral.integral_of_le hab, e,
    integral_finsetSum _ (fun _ _ => (integrable_const _).indicator measurableSet_Iic),
    ← et, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, ← add_smul, add_max, add_sub_cancel, add_zero, max_comm]

lemma tendsto_window_point {s : Fin m → ℝ} (hs : Antitone s) (hd : d ⊥ = 0) :
    Tendsto (fun b => window d (-b) b (C.point s)) atTop
      (𝓝 (∑ i, s i • (d (C.hi i) - d (C.lo i)))) := by
  obtain ⟨M,hM⟩ := (finite_range (fun i => |s i|)).bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop M] with b hb hb'
  rw [window_point C (neg_nonpos.mpr hb |>.trans hb) hs hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := abs_le.mp ((hM (mem_range_self i)).trans hb')
  rw [min_eq_right hi.2, max_eq_right hi.1]

lemma layer_point {s : Fin m → ℝ} (hs : Antitone s) (hd : d ⊥ = 0) :
    layer d (C.point s) = ∑ i, s i • (d (C.hi i) - d (C.lo i)) :=
  (tendsto_window_point C hs hd).limUnder_eq

end Chain

end OAI.NumberTheory.Langlands.BlochKato.HS
