module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal

/-!
# Least choice of optimum: persistence from the right
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped ENNReal Topology

namespace Duet

open Langlands

variable {S : Space} {h : S.Gauge} {X W U : Cut S} {d s : ℝ}

/-- At posted rate `d`. -/
structure First (h : S.Gauge) (d : ℝ) (X W : Cut S) : Prop extends h.Best d X W where
  least {Y} : X ≤ Y → h.bill d Y ≤ ENNReal.ofReal (h.bid d X) → W ≤ Y

theorem first_exists (h : S.Gauge) (hd : 0 ≤ d) (X : Cut S) : ∃ W, First h d X W := by
  obtain ⟨W, k⟩ := h.bid_least hd X
  refine ⟨W, ⟨k.1.1, k.1.2, ?_, ?_⟩, fun {Y} xy b => k.2 ⟨xy,
    le_antisymm b (h.bid_le_bill d xy)⟩⟩
  · intro r hX
    apply Space.Gauge.supports_least _ k
    intro g hg U e
    rwa [← hX g hg, Cut.smul_le_smul, Space.Gauge.bill_smul, Space.Gauge.bid_smul]
  · obtain ⟨Y, best⟩ := h.best_exists hd X
    exact fun f le => (k.2 ⟨best.le, best.bill⟩).trans (best.bound f le)

theorem tilt_bill (hd : 0 ≤ d) (w : h.Best d X W) (u : h.Paid U) (s : ℝ) :
    h.cash (U ⊓ W) + s * (U ⊓ W).rk + (s - d) * U.gap W ≤ h.cash U + s * U.rk := by
  have le := (u.sup w.paid).bid_le hd (w.le.trans le_sup_right)
  rw [← w.cash_eq hd, Cut.rk_sup] at le
  rw [Cut.gap_def]
  linear_combination u.submod w.paid + le

theorem best_anti (hd : 0 ≤ d) (w : h.Best d X W) (lt : d < s) (u : h.Best s X U) :
    U ≤ W := by
  have le := tilt_bill hd w u.paid s
  have hs := hd.trans lt.le
  rw [u.cash_eq hs] at le
  have k := (u.paid.inf w.paid).bid_le hs (le_inf u.le w.le)
  apply Cut.gap_nonpos.mp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linear_combination le + k

theorem First.radius (w : First h d X W) (hd : 0 ≤ d) {δ : ℝ} (small : 0 < δ) :
    ∃ s U, d < s ∧ s < d + 1 ∧ h.Best s X U ∧ W.rk - U.rk ≤ δ := by
  obtain ⟨r, dec, gt, t⟩ := exists_seq_strictAnti_tendsto d
  have hr n := hd.trans (gt n).le
  choose V v using fun n => h.best_exists (hr n) X
  have le n := best_anti hd w.toBest (gt n) (v n)
  have b : BddAbove (range V) := ⟨W, forall_mem_range.mpr le⟩
  have lim := Cut.tendsto_span_mono b
    (monotone_nat_of_le_succ (fun n => best_anti (hr _) (v _) (dec (Nat.lt_succ_self n)) (v n)))
  have e : Cut.span V = W := by
    refine le_antisymm ((Cut.span_le_iff b).mpr le)
      (w.least ((v 0).le.trans (Cut.le_span b 0)) ?_)
    have t' := ENNReal.tendsto_ofReal (((t.sub_const d).mul_const W.rk).const_add (h.bid d X))
    rw [sub_self, zero_mul, add_zero] at t'
    apply (h.bill_objective hd).lsc.isClosed_epigraph.mem_of_tendsto (lim.prodMk_nhds t')
    refine Eventually.of_forall fun n => le_trans ?_
      (((v n).bill).le.trans (ENNReal.ofReal_le_ofReal (w.tangent hd (hr n))))
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (gt n).le (V n).rk_nonneg))
  rw [e] at lim
  have k := lim.cut_rk.const_sub W.rk
  rw [sub_self] at k
  obtain ⟨n, a, b⟩ := ((t.eventually (eventually_lt_nhds (lt_add_one d))).and
    (k.eventually_le_const small)).exists
  exact ⟨_, _, gt n, a, v n, b⟩

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
