module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Tail
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Quarter.Stability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped RealInnerProductSpace Topology

namespace LerayHopf

open scoped FastVector FastLp FastSob

/-- Sequence used to construct a solution. -/
public structure Approx (ν : ℝ) (f : H0) (v : ℕ → ℝ → H1) : Prop where
  init : Tendsto (fun n => toH0 (v n 0)) atTop (𝓝 f)
  cont : ∀ n, ContinuousOn (v n) (Ici 0)
  sol : ∀ n t, 0 ≤ t → Solenoidal (v n t)
  energy (n) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖toH0 (v n t)‖ ^ 2 + 2 * ν * (∫ r in s..t, gradSq (v n r)) ≤ ‖toH0 (v n s)‖ ^ 2
  lipschitz {φ : H3} (hφ : Solenoidal φ) :
    ∃ C > 0, ∀ n, ∀ s ≥ 0, ∀ t ≥ s,
      |⟪toH0 (v n t), toH0 φ⟫ - ⟪toH0 (v n s), toH0 φ⟫| ≤ C * (t - s)
  residual {φ : H3} (hφ : Solenoidal φ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => ⟪toH0 (v n t), toH0 φ⟫ - ⟪toH0 (v n 0), toH0 φ⟫
      - ∫ s in 0..t, weakRhs ν 1 (toH0 (v n s)) φ) atTop (𝓝 0)
  tight (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n in atTop, tailMass R (toH0 (v n t)) ≤ ε

/-! ## Switching between NS and heat -/

def Allowed (M timeLeft : ℝ) (f : H3) (c : ℝ) : Prop :=
  c = 1 ∨ c = 0 ∧ (0 < timeLeft → M < ‖toH1 f‖)

/-- All we need from a switching trajectory: including that before horizon `L` it can
only be running heat (convection coefficient `c = 0`) while strictly above threshold `M`. -/
structure Switching (ν M L : ℝ) (u : ℝ → H3) : Prop where
  cont : ContinuousOn u (Ici 0)
  sol (t : ℝ) : 0 ≤ t → Solenoidal (u t)
  step (t : ℝ) : 0 ≤ t → ∃ c, Allowed M (L - t) (u t) c ∧
    HasDerivWithinAt (fun s => toH0 (u s)) (rhs ν c (u t)) (Ioi t) t

def Starts (ν M L : ℝ) (f : H3) : Prop :=
  ∃ u, u 0 = f ∧ Switching ν M L u

variable {ν M L : ℝ}

section Construction
variable (hν : 0 < ν)
include hν

/-- Prepend one segment to a switching trajectory. -/
lemma prepend {f : H3} (hf : Solenoidal f) {c T : ℝ} (hT : 0 ≤ T)
    (hl : T < SobolevSolution.lifespan ν c f)
    (ha : ∀ t ∈ Ico 0 T, Allowed M (L - t) (SobolevSolution.solution ν c f t) c)
    (tail : Starts ν M (L - T) (SobolevSolution.solution ν c f T)) :
    Starts ν M L f := by
  obtain ⟨u, h0, hu⟩ := tail
  let v t := if t < T then SobolevSolution.solution ν c f t else u (t - T)
  have left t (ht : t ≤ T) : v t = SobolevSolution.solution ν c f t := by
    rcases ht.lt_or_eq with lt | rfl
    · exact ite_eq_left lt
    · simpa only [v, lt_self_iff_false, ite_false, sub_self] using h0
  have right t (ht : T ≤ t) : v t = u (t - T) := ite_eq_right ht.not_gt
  refine ⟨v, (left _ hT).trans ((lwp hν c).solution_zero _), ?_, ?_, ?_⟩
  · have a := ((lwp hν c).continuous hl).congr (g := v) fun _ hs => left _ hs.2
    have b : ContinuousOn v (Ici T) :=
      (hu.cont.comp (f := fun t => t - T) ((continuousOn_id (s := Ici T)).sub continuousOn_const)
        (fun t ht => show 0 ≤ t - T from sub_nonneg.mpr ht)).congr fun _ => right _
    rw [← Icc_union_Ici_eq_Ici hT]
    exact a.union_of_isClosed b isClosed_Icc isClosed_Ici
  · intro t ht
    rcases le_total t T with h | h
    · rw [left t h]
      exact (lwp hν c).solenoidal hf ht ((EReal.coe_le_coe h).trans_lt hl)
    · rw [right t h]
      exact hu.sol _ (sub_nonneg.mpr h)
  · intro t ht
    rcases lt_or_ge t T with h | h
    · rw [left t h.le]
      refine ⟨c, ha _ ⟨ht, h⟩, (sol_right hν hl ⟨ht, h⟩).congr_of_eventuallyEq ?_
        (congrArg toH0 (left t h.le))⟩
      filter_upwards [Ioo_mem_nhdsGT h] with s hs using congrArg toH0 (left s hs.2.le)
    · obtain ⟨c', ha', hd⟩ := hu.step _ (sub_nonneg.mpr h)
      rw [sub_sub_sub_cancel_right] at ha'
      rw [right t h]
      refine ⟨c', ha', ?_⟩
      have shift := hd.scomp (h := (· - T)) t ((hasDerivWithinAt_id t (Ioi t)).sub_const T)
        (fun s hs => show t - T < s - T from (sub_lt_sub_iff_right _).mpr hs)
      rw [one_smul] at shift
      apply shift.congr_of_eventuallyEq _ (congrArg toH0 (right t h))
      filter_upwards [self_mem_nhdsWithin] with s hs using
        congrArg toH0 (right s (h.trans (le_of_lt hs)))

/-- First wait for the H¹ norm to become small. -/
lemma wait {f : H3} (hf : Solenoidal f)
    (hit : ∀ r, 0 < r → r ≤ L → ∀ g : H3, Solenoidal g → ‖toH1 g‖ ≤ M → Starts ν M r g) :
    Starts ν M L f := by
  have life (t : ℝ) (ht : 0 ≤ t) : t < SobolevSolution.lifespan ν 0 f := by
    obtain ⟨r, hr, _, -, H⟩ := SobolevSolution.short_bound ℝ (.polynomial 3) (by decide) hν
    exact (H le_rfl f ht (by simpa using hr.le)).1
  let u := SobolevSolution.solution ν 0 f
  have cu : ContinuousOn u (Ici 0) := by
    intro t ht
    obtain ⟨s, hs⟩ := exists_gt t
    apply ((lwp hν 0).continuous (life s (le_trans ht hs.le)) t
      ⟨ht, hs.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs))
  have sol t (ht : 0 ≤ t) : Solenoidal (u t) := (lwp hν 0).solenoidal hf ht (life t ht)
  by_cases h : ∀ t ∈ Ico 0 L, M < ‖toH1 (u t)‖
  · -- No hit before horizon: heat forever.
    refine ⟨u, (lwp hν 0).solution_zero _, cu, sol, fun t ht => ?_⟩
    obtain ⟨s, hs⟩ := exists_gt t
    exact ⟨0, .inr ⟨rfl, fun a => h t ⟨ht, sub_pos.mp a⟩⟩,
      sol_right hν (life s (ht.trans hs.le)) ⟨ht, hs⟩⟩
  · -- Stop at the first hit, and continue using the hypothesis `hit`.
    push Not at h
    obtain ⟨t, ht, htM⟩ := h
    have closed := (toH1.continuous.comp_continuousOn cu).norm.preimage_isClosed_of_isClosed
      isClosed_Ici (isClosed_Iic (a := M))
    obtain ⟨s, ⟨hs, hsM⟩, least⟩ := show ∃ _, _ from
      ⟨_, closed.isLeast_csInf ⟨t, ht.1, htM⟩ ⟨0, fun _ hr => hr.1⟩⟩
    have hsL := (least (a := t) ⟨ht.1, htM⟩).trans_lt ht.2
    refine prepend hν hf hs (life s hs) ?_
      (hit _ (sub_pos.mpr hsL) (sub_le_self _ hs) (u s) (sol _ hs) hsM)
    intro r hr
    exact .inr ⟨rfl, fun _ => lt_of_not_ge fun h => (least ⟨hr.1, h⟩).not_gt hr.2⟩

theorem starts {f : H3} (hf : Solenoidal f) :
    Starts ν M L f := by
  obtain ⟨T, hT, dwell⟩ := Quarter.dwell hν M
  obtain ⟨k, hk⟩ := exists_nat_gt (L / T)
  rw [div_lt_iff₀ hT] at hk
  -- `L < k*T` leaves room for at most `k` more NS segments.
  induction k generalizing f L with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hk
    exact wait hν hf (fun _ hr hrL => (hk.not_ge (hr.le.trans hrL)).elim)
  | succ k ih =>
    refine wait hν hf (fun r _ hrL g hg small => ?_)
    refine prepend hν hg hT.le (dwell g small) (fun _ _ => .inl rfl) (ih ?_ ?_)
    · exact (lwp hν 1).solenoidal hg hT.le (dwell g small)
    · simpa [sub_lt_iff_lt_add, add_mul] using hrL.trans_lt hk

end Construction

/-! ## Estimates -/

-- Integrate a principal term `p` and error bound `E` for a right derivative.
lemma residual_le {s t : ℝ} (h : s ≤ t) {g p E : ℝ → ℝ}
    (hg : ContinuousOn g (Icc s t)) (hp : ContinuousOn p (Icc s t))
    (he : ContinuousOn E (Icc s t))
    (hd : ∀ r ∈ Ioo s t, ∃ d, HasDerivWithinAt g d (Ioi r) r ∧ |d - p r| ≤ E r) :
    |g t - g s - ∫ r in s..t, p r| ≤ ∫ r in s..t, E r := by
  choose! g' deriv bound using hd
  have ip := hp.intervalIntegrable_of_Icc h (μ := volume)
  have ie := he.intervalIntegrable_of_Icc h (μ := volume)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← intervalIntegral.integral_add ip ie]
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le h hg deriv
      (hp.add he).integrableOn_Icc fun _ hr => sub_le_iff_le_add'.mp (abs_le.mp (bound _ hr)).2
  · rw [sub_le_comm, ← intervalIntegral.integral_sub ip ie]
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le h hg deriv
      (hp.sub he).integrableOn_Icc fun _ hr => sub_le_comm.mp (abs_sub_le_iff.mp (bound _ hr)).2

namespace Switching
variable {u : ℝ → H3}

lemma contL2 (hu : Switching ν M L u) :
    ContinuousOn (fun t => toH0 (u t)) (Ici 0) :=
  toH0.continuous.comp_continuousOn hu.cont

lemma contGradSq (hu : Switching ν M L u) :
    ContinuousOn (fun t => gradSq (toH1 (u t))) (Ici 0) :=
  (continuous_gradSq.comp toH1.continuous).comp_continuousOn hu.cont

lemma energy (hu : Switching ν M L u) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖toH0 (u t)‖ ^ 2 + 2 * ν * (∫ r in s..t, gradSq (toH1 (u r))) =
      ‖toH0 (u s)‖ ^ 2 := by
  have sub : Icc s t ⊆ Ici 0 := fun _ hr => hs.trans hr.1
  refine energy_eq ht (hu.cont.mono sub) fun r hr => ?_
  have hr0 := hs.trans hr.1.le
  obtain ⟨c, -, hd⟩ := hu.step _ hr0
  exact ⟨hu.sol _ hr0, c, hd⟩

lemma bounds (hu : Switching ν M L u) (hν : 0 < ν) {B : ℝ} (hb : ‖toH0 (u 0)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖toH0 (u t)‖ ≤ B ∧ (∫ r in 0..t, gradSq (toH1 (u r))) ≤ B ^ 2 / (2 * ν) := by
  have p : 0 < 2 * ν := by positivity
  have h := (hu.energy le_rfl ht).trans_le (pow_le_pow_left₀ (norm_nonneg _) hb _)
  constructor
  · exact (kinetic_le hν ht (fun _ => gradSq_nonneg _) (hu.energy le_rfl ht).le).trans hb
  · exact (le_div_iff₀' p).mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

-- For the time equicontinuity and residual estimates.
lemma test (hu : Switching ν M L u) {φ : H3} (hφ : Solenoidal φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) {p E : ℝ → ℝ}
    (hp : ContinuousOn p (Icc s t)) (he : ContinuousOn E (Icc s t))
    (cost : ∀ r ∈ Ioo s t, ∀ c, Allowed M (L - r) (u r) c →
      |weakRhs ν c (toH0 (u r)) φ - p r| ≤ E r) :
    |⟪toH0 (u t), toH0 φ⟫ - ⟪toH0 (u s), toH0 φ⟫ - ∫ r in s..t, p r| ≤
      ∫ r in s..t, E r := by
  apply residual_le ht ((hu.contL2.mono (fun _ hr => hs.trans hr.1)).inner
    continuousOn_const) hp he
  intro r hr
  obtain ⟨c, hc, hd⟩ := hu.step _ (hs.trans hr.1.le)
  refine ⟨_, ?_, cost _ hr _ hc⟩
  simpa only [inner_zero_right, zero_add, rhs_weak _ _ _ hφ]
    using hd.inner ℝ (hasDerivWithinAt_const r _ (toH0 φ))

end Switching

lemma weak_constant (ν B : ℝ) (φ : H3) :
    ∃ K > 0, ∀ f, ‖f‖ ≤ B →
      |weakRhs ν 1 f φ| + |weakRhs ν 0 f φ| ≤ K := by
  obtain ⟨a, ha, h⟩ := weak_bound ν 1 B
  obtain ⟨b, hb, k⟩ := weak_bound ν 0 B
  exact ⟨a * ‖φ‖ + b * ‖φ‖ + 1, by positivity, fun f hf =>
    (add_le_add (h _ hf _) (k _ hf _)).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- The choice of threshold: given `B` bounding L², use √(B² + L). Then
any heat step before horizon `L` is paid by dissipation (`gradSq ≥ L`). -/
lemma residual_cost {B K : ℝ} (hL : 0 < L) {f : H3} {r c : ℝ} (hr : r < L)
    (hc : Allowed (Real.sqrt (B ^ 2 + L)) (L - r) f c) (hb : ‖toH0 f‖ ≤ B)
    {φ : H3} (hk : |weakRhs ν 1 (toH0 f) φ| + |weakRhs ν 0 (toH0 f) φ| ≤ K) :
    |weakRhs ν c (toH0 f) φ - weakRhs ν 1 (toH0 f) φ| ≤ K / L * gradSq (toH1 f) := by
  have hK : 0 ≤ K / L := div_nonneg
    ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hk) hL.le
  rcases hc with rfl | ⟨rfl, h⟩
  · rw [sub_self, abs_zero]
    exact mul_nonneg hK (gradSq_nonneg _)
  · have gt := (Real.sqrt_lt (by positivity) (norm_nonneg _)).mp (h (sub_pos.mpr hr))
    rw [norm_H1_sq, toH0_toH1] at gt
    have hL' := le_of_add_le_add_left (gt.le.trans (add_le_add_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) _))
    rw [abs_sub_comm]
    apply ((abs_sub _ _).trans hk).trans
    exact (div_mul_cancel₀ K hL.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hL' hK)

lemma tight (hν : 0 < ν) {f : H0} {u : ℕ → ℝ → H3}
    {M L : ℕ → ℝ} (hu : ∀ n, Switching ν (M n) (L n) (u n))
    (init : Tendsto (fun n => toH0 (u n 0)) atTop (𝓝 f))
    {B : ℝ} (hb : ∀ n, ‖toH0 (u n 0)‖ ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n in atTop, tailMass R (toH0 (u n t)) ≤ ε := by
  let H := B ^ 2 / (2 * ν)
  let δ := ε / ((t + H) + 1)
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) (by positivity)
  have den := add_pos_of_nonneg_of_pos (add_nonneg ht hH) zero_lt_one
  have hδ : 0 < δ := div_pos hε den
  obtain ⟨R, hR, A, tail, hf, cost⟩ := TailProof.cutoff ν 1 B f hν hδ
  refine ⟨R, hR, ?_⟩
  -- Eventual smallness of cutoff mass at t = 0.
  have h := ((A.continuous.tendsto f).comp init).inner (𝕜 := ℝ) init
  filter_upwards [h.eventually (gt_mem_nhds hf)] with n hn
  -- Through time t, growth of cutoff mass is controlled by dissipation.
  let G r := toH0 (u n r)
  have cg : ContinuousOn G (Icc 0 t) :=
    (hu n).contL2.mono Icc_subset_Ici_self
  have cd := (hu n).contGradSq.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  choose! c hc hd using (hu n).step
  have cut : ⟪A (G t), G t⟫ - ⟪A (G 0), G 0⟫ ≤ ∫ r in 0..t, δ * (1 + gradSq (toH1 (u n r))) := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      ((A.continuous.comp_continuousOn cg).inner cg)
      (fun r hr => (A.hasFDerivAt.comp_hasDerivWithinAt r (hd _ hr.1.le)).inner ℝ (hd _ hr.1.le))
      (continuousOn_const.mul (continuousOn_const.add cd)).integrableOn_Icc ?_
    intro r hr
    rw [add_comm]
    refine cost (c := c r) ?_ ((hu n).sol _ hr.1.le) ((hu n).bounds hν (hb n) hr.1.le).1
    rcases hc r hr.1.le with h | ⟨h, -⟩ <;> simp [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const (cd.intervalIntegrable_of_Icc ht), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one] at cut
  calc
    _ ≤ ⟪A (G t), G t⟫ := tail _
    _ ≤ δ * (t + H) + δ :=
      (sub_le_iff_le_add.mp cut).trans (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add_right ((hu n).bounds hν (hb n) ht).2 _) hδ.le)
        (le_of_lt hn))
    _ = ε := by rw [← mul_add_one, div_mul_cancel₀ _ den.ne']

/-! ## Collecting the properties for passage to the limit -/

public theorem construct {ν : ℝ} (hν : 0 < ν) {f : H0} (hf : Solenoidal f) : ∃ v, Approx ν f v := by
  obtain ⟨g, hg, ini⟩ := approx_H3 (by decide) hf
  obtain ⟨B, hb⟩ := ini.norm.bddAbove_range
  obtain ⟨L, hL, top⟩ : ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ Tendsto L atTop atTop :=
    ⟨fun n => n + 1, fun _ => by positivity, tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop⟩
  choose u u0 hu using fun n => starts (L := L n) (M := Real.sqrt (B ^ 2 + L n)) hν (hg n)
  have init : Tendsto (fun n => toH0 (u n 0)) atTop (𝓝 f) := by simpa only [u0] using ini
  have bound n : ‖toH0 (u n 0)‖ ≤ B := by rw [u0]; exact hb ⟨n, rfl⟩
  refine ⟨fun n t => toH1 (u n t), ?_,
    fun n => toH1.continuous.comp_continuousOn (hu n).cont, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [toH0_toH1] using init
  · intro n t ht
    rw [toH1_coe]
    exact (hu n).sol _ ht
  · intro n s t hs ht
    simpa only [toH0_toH1] using ((hu n).energy hs ht).le
  · -- Lipschitz against a fixed test, from uniform bound on the weak right sides.
    intro φ hφ
    obtain ⟨K, hK, hk⟩ := weak_constant ν B φ
    refine ⟨K, hK, fun n s hs t ht => ?_⟩
    have q := (hu n).test hφ hs ht (continuousOn_const (c := 0))
      (continuousOn_const (c := K)) ?_
    · rw [mul_comm K]
      simpa [toH0_toH1] using q
    · intro r hr c hc
      have h := hk _ ((hu n).bounds hν (bound n) (hs.trans hr.1.le)).1
      rw [sub_zero]
      rcases hc with rfl | ⟨rfl, -⟩
      · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
      · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) h
  · -- Vanishing residual by `residual_cost` and uniform dissipation bound.
    intro φ hφ t ht
    obtain ⟨K, hK, hk⟩ := weak_constant ν B φ
    simp only [toH0_toH1]
    have rate : Tendsto (fun n => K / L n * (B ^ 2 / (2 * ν))) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_nhds.div_atTop top).mul_const _
    refine squeeze_zero_norm' ?_ rate
    filter_upwards [top.eventually (eventually_ge_atTop t)] with n hn
    rw [Real.norm_eq_abs]
    refine ((hu n).test hφ le_rfl ht
      (((weak_cont ν 1).uncurry_right φ).comp_continuousOn
        ((hu n).contL2.mono Icc_subset_Ici_self))
      ((continuousOn_const (c := K / L n)).fun_mul ((hu n).contGradSq.mono Icc_subset_Ici_self))
      (fun r hr c hc => ?_)).trans ?_
    · have b := ((hu n).bounds hν (bound n) hr.1.le).1
      exact residual_cost (hL n) (hr.2.trans_le hn) hc b (hk _ b)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hu n).bounds hν (bound n) ht).2
        (div_nonneg hK.le (hL n).le)
  · simpa only [toH0_toH1] using tight hν hu init bound

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
