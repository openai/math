module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Bell
public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Tickets
public import OAI.NumberTheory.Langlands.Degree.EnergyGuard
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Locking prices from call inequalities

The `Mirror` criterion gets a sharp energy bound for the whole grid
from testing strikes at individual prices and comparing to reference
laws (from T). First see a degree bound for each prefix by taking
a tail; it must be equality from the aggregate strict-price test alone.
Thus we get a cellwise call bound, before integration (so applicable
even when energy is infinite).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open Crossover
open scoped ENNReal
variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {n : ℕ}

private lemma rigid {s : Fin n → ℝ} (hs : StrictAnti s)
    (g : Fin (n+1) → ℝ) (lo : g 0 = 0) (hi : g (Fin.last n) = 0) (nn : ∀ i, 0 ≤ g i) :
    ((∑ i, s i * (g i.succ - g i.castSucc)) ≤ 0 → ∀ i, g i = 0) := by
  let w : Fin (n+1) → ℝ := Fin.lastCases 0 s
  have e : ∑ i, s i * (g i.succ - g i.castSucc)
      = ∑ i, (s i - w i.succ) * g i.succ := by
    have h := FlagChain.sum_sub_succ (fun i => w i * g i)
    rw [hi, lo, mul_zero, mul_zero, sub_self] at h
    apply sub_eq_zero.mp
    rw [← h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, Fin.lastCases_castSucc]
    ring
  rw [e]
  have d (i) (h : g (Fin.succ i) ≠ 0) : 0 < (s i - w i.succ) * g i.succ := by
    refine mul_pos (sub_pos.mpr ?_) (lt_of_le_of_ne (nn _) (Ne.symm h))
    generalize v : i.succ = j at *
    induction j using Fin.lastCases with
    | last => exact (h hi).elim
    | cast k =>
      rw [show w k.castSucc = s k by simp [w]]
      exact hs (show i.succ ≤ k.castSucc from v.le)
  have dn (i) : 0 ≤ (s i - w i.succ) * g i.succ :=
    if h : _ then (d i h).le else by simp [not_ne_iff.mp h]
  intro h j
  have he := le_antisymm h (Finset.sum_nonneg fun i _ => dn i)
  cases j using Fin.cases with
  | zero => exact lo
  | succ i =>
    by_contra! h
    exact (d i h).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => dn i)).mp he i (Finset.mem_univ _))

/-- Compare degree on a grid against a vector of predicted cell slopes (T).
Strictly decreasing prices; degree pays in aggregate for the prediction;
in reverse, any cell test fits under a sum of price-dependent call residuals.
We deduce `cell`, `call_le`: the means are predicted exactly and calls are
upper bounded by prediction. Compare sw-slopes L3002–55. -/
structure Mirror (D : Degree M) (C : FlagChain M n)
    (T : ∀ k, Score (C.Cell k)) (s : Fin n → ℝ) : Prop where
  fin (i) : D (C.cut i) ≠ ⊥
  strict : StrictAnti s
  finite (k) : (T k).L1
  total : D.total = ∑ k, (T k).mean
  paid : ∑ k, s k * (T k).mean ≤ quote D C s
  test (k : Fin n) {x : M} (lo : C.lo k ≤ x) (hi : x ≤ C.hi k) (hx : D x ≠ ⊥) (z : ℝ) :
    D.netR z x ≤ ∑ j, residual (T j).law z (s j - s k)

namespace Mirror

open Probability.Langlands

variable {D : Degree M} {C : FlagChain M n}
    {T : ∀ k, Score (C.Cell k)} {s : Fin n → ℝ}
    (m : Mirror D C T s)
local notation "bill" => prefixSum (fun k => Score.mean (T k))

include m

private theorem isolated (k : Fin n) {x : M}
    (lo : C.lo k ≤ x) (hi : x ≤ C.hi k) (hx : D x ≠ ⊥) (z : ℝ) :
    D.netR z x ≤ bill k.castSucc - z * rk (C.lo k) + callPayoff (T k).law z := by
  refine (m.test k lo hi hx z).trans_eq ?_
  rw [show callPayoff (T k).law z =
      ∑ j, if j = k then callPayoff (T j).law z else 0 by simp,
      FlagChain.lo, ← prefix_mass]
  unfold prefixSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold residual
  rcases lt_trichotomy j k with p|rfl|p
  · have a : j.castSucc < k.castSucc := p
    rw [ite_eq_left (sub_pos.mpr (m.strict p)), ite_eq_left a, ite_eq_left a, ite_eq_right p.ne,
      Score.law_real_univ, C.rk_top_cell, add_zero]
    rfl
  · simp
  · have a : k.castSucc < j.castSucc := p
    have b := sub_neg.mpr (m.strict p)
    rw [ite_eq_right b.not_gt, ite_eq_right b.ne, ite_eq_right a.not_gt, ite_eq_right a.not_gt, ite_eq_right p.ne']
    ring

private theorem total_eq :
    (D (C.cut (Fin.last n))).toReal = bill (Fin.last n) := by
  rw [C.cut_last, prefix_last]
  exact m.total

open Filter Topology

private theorem upper (i) : (D (C.cut i)).toReal ≤ bill i := by
  induction i using Fin.lastCases with
  | last => exact m.total_eq.le
  | cast k =>
    change (D (C.lo k)).toReal ≤ _
    have t := tendsto_callPayoff_atTop (m.finite k)
    refine sub_nonpos.mp (ge_of_tendsto t (Eventually.of_forall fun z => ?_))
    have h := m.isolated k le_rfl (C.le k) (m.fin _) z
    rw [Degree.netR] at h
    linarith only [h]

private theorem exact (i) : (D (C.cut i)).toReal = bill i := by
  let g := fun j => bill j - (D (C.cut j)).toReal
  have h := rigid m.strict g (by simp [g]) (sub_eq_zero.mpr m.total_eq.symm)
    (fun _ => sub_nonneg.mpr (m.upper _))
  refine (sub_eq_zero.mp (h ?_ i)).symm
  refine Eq.trans_le ?_ (sub_nonpos.mpr m.paid)
  rw [quote, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [g]
  rw [sub_sub_sub_comm, prefix_inc, increment m.fin, mul_sub]

theorem cell (k) : (Crossover.slope D C k).mean = (T k).mean := by
  rw [← increment m.fin, m.exact, m.exact, prefix_inc]

private theorem profit_le (k t) :
    (D.slice' (C.le k)).profit t ≤ (T k).degree.profit t := by
  obtain ⟨x,l,r,hx,e⟩ := D.profit_slice_attain (C.le k) (m.fin _) (m.fin _) t
  rw [e, Degree.profit_eq_callPayoff, Score.hn_degree (m.finite k), sub_le_iff_le_add]
  refine (m.isolated k l r hx t).trans_eq ?_
  rw [Degree.netR, ← m.exact]
  exact add_comm ..

theorem call_le (k t) :
    callPayoff (Crossover.slope D C k).law t ≤ callPayoff (T k).law t := by
  simpa only [Degree.profit_eq_callPayoff, Score.hn_degree (m.finite k)] using m.profit_le k t

variable [Degree.EnergyAPI.{0}] (sq : ∀ k, (T k).L2)
include sq

private theorem step (k) :
    (D.slice' (C.le k)).energy ≤ ENNReal.ofReal ((T k).pair (T k)) := by
  let E := (T k).degree
  have hn : E.hn = T k := Score.hn_degree (m.finite k)
  have h : E.hn.L2 := hn.symm ▸ sq k
  have cost : E.energy = ENNReal.ofReal ((T k).pair (T k)) := by
    rw [← hn, ← E.ef.energy_eq_pair h, ENNReal.ofReal_toReal ((E.energy_lt_top).mpr h).ne]
  have tot : (D.slice' (C.le k)).total = E.total := by
    rw [← Degree.mean_hn, ← Degree.mean_hn E, hn]
    exact m.cell k
  rw [← cost, E.ef.energy_eq, (Degree.ef _).energy_eq]
  refine mul_le_mul_right (MeasureTheory.lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) _
  rw [Degree.loss, Degree.loss, tot]
  exact add_le_add (m.profit_le k t) (sub_le_sub_right (m.profit_le k (-t)) _)

theorem energy :
    D.gridEnergy C ≤ ENNReal.ofReal (∑ k, (T k).pair (T k)) := by
  rw [Degree.gridEnergy_eq _ _ m.fin, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_le_sum fun k _ => m.step sq k
  · intro k _
    exact Score.pair_self_nonneg _

end Mirror

end OAI.NumberTheory.Langlands.BlochKato.Warp
