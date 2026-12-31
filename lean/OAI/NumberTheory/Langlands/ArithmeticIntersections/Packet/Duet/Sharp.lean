module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Right
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Dot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit

/-!
# Quantitative selection of the supported witness

Submodular uncrossing controls near-minimizers as well as minimizers.
Tilting the bid and penalizing the constraint lets us select cuts near
the least optimum. This converts the local ledger results to sharp
local (two-packet raw) recovery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped ENNReal Topology

namespace Duet

section
variable {S : Space} {h : S.Gauge} {X W U V : Cut S} {d s t a δ : ℝ}

theorem soft_floor (ht : 0 ≤ t) (ha : t ≤ a) (v : h.Paid V) (X : Cut S) :
    h.soft t (a - t) X + t * X.rk ≤ h.cash V + t * V.rk + a * X.gap V := by
  refine (add_le_add (v.soft_le_add ht (sub_nonneg.mpr ha) X) le_rfl).trans ?_
  rw [Space.Gauge.drift, Cut.gap_def, Cut.gap_def, inf_comm]
  exact le_of_eq (by ring)

private def Floor (h : S.Gauge) (X : Cut S) (t a δ : ℝ) : Prop :=
  ∀ V, h.Paid V → h.bid t X ≤ h.cash V + t * V.rk + a * X.gap V + δ

private theorem eventually_floor (h : S.Gauge) (X : Cut S) (ht : 0 ≤ t) (hd : 0 < δ) :
    ∀ᶠ a in atTop, Floor h X t a δ := by
  have shift : Tendsto (fun a => a - t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have lim := ((h.tendsto_soft_bid ht X).comp shift).add_const (t * X.rk)
  rw [sub_add_cancel] at lim
  filter_upwards [eventually_ge_atTop t, lim.eventually_const_le (sub_lt_self _ hd)]
    with a ha le V v
  exact sub_le_iff_le_add.mp (le.trans (soft_floor ht ha v X))

private theorem overflow (hd : 0 ≤ d) (ha : 0 ≤ a) (w : h.Best d X W)
    (ft : Floor h X t a δ) (v : h.Paid V)
    (k : h.cash V + t * V.rk + a * X.gap V ≤ h.bid t X + δ) :
    (t - d) * V.gap W ≤ 2 * δ := by
  have sub : X.gap (V ⊓ W) ≤ X.gap V := by
    have le := Cut.gap_inf X V X W
    rwa [inf_idem, Cut.gap_of_le w.le, add_zero] at le
  linear_combination k + ft _ (v.inf w.paid) + tilt_bill hd w v t + a * sub

private theorem deficit (hs : 0 ≤ s) (ht : 0 ≤ t) (u : h.Best s X U)
    (fs : Floor h X s a δ) (v : h.Paid V)
    (k : h.cash V + t * V.rk + a * X.gap V ≤ h.bid t X + δ) :
    (s - t) * (U.rk - V.rk) ≤ 2 * δ := by
  linear_combination k + fs _ v + u.tangent hs ht

/-- Sharp selection at the least optimizer. -/
theorem First.sharp (w : First h d X W) (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ t a δ : ℝ, 0 ≤ t ∧ 0 ≤ a ∧ 0 < δ ∧
      ∀ V c, h.Paid V → h.cash V ≤ c → c + t * V.rk + a * X.gap V ≤ h.bid t X + δ →
        dist V W ≤ ε ∧ c ≤ h.cash W + ε := by
  let r := ε / (8 + 3*d)
  have hr : 0 < r := div_pos he (by positivity)
  have e : r * (8 + 3*d) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s, U, lt, hi, u, near⟩ := w.radius hd hr
  let z := (s - d)/2
  have hz : 0 < z := half_pos (sub_pos.mpr lt)
  let t := d + z
  have ht : 0 ≤ t := add_nonneg hd hz.le
  have pos := mul_pos hz hr
  have hs := hd.trans lt.le
  obtain ⟨a, ha, ft, fs⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_floor h X ht pos).and (eventually_floor h X hs pos))).exists
  refine ⟨t, a, _, ht, ha, pos, ?_⟩
  intro V c v pay k
  have k' := (add_le_add (add_le_add pay le_rfl) le_rfl).trans k
  have gap : V.gap W ≤ 2*r := by
    apply le_of_mul_le_mul_left _ hz
    have le := overflow hd ha w.toBest ft v k'
    rw [show t-d=z from add_sub_cancel_left ..] at le
    linear_combination le
  have rank : W.rk - V.rk ≤ 3*r := by
    apply le_of_mul_le_mul_left _ hz
    have le := deficit hs ht u fs v k'
    rw [show s-t=z by unfold t z; ring] at le
    linear_combination le + z * near
  constructor
  · rw [Cut.dist_eq_gap, Cut.gap_def, Cut.gap_def, inf_comm W]
    rw [Cut.gap_def] at gap
    linear_combination 2 * gap + rank + e + hr.le + (3*r) * hd
  · have hi' : z ≤ 1 := by unfold z; linarith only [hi]
    have eq := w.cash_eq hd
    have tn := w.tangent hd ht
    unfold t at *
    linear_combination k + a * X.gap_nonneg V + tn - eq +
      (d + z) * rank + (4*r) * hi' + 4 * hr.le + e

end

variable {K : WordKit} {T : K.Stabilization} {h : K.Height} {w : Word} {e : w.Placement}
variable {X W : Cut T.space}

theorem Ticket.first (k : Ticket T h e X) {d : ℝ} (hd : 0 ≤ d) (f : First (T.gauge h) d X W) :
    Press T h e W := by
  intro _ ε he
  obtain ⟨_, _, _, t, a, d, sharp⟩ := f.sharp hd he
  obtain ⟨x, _, p, u⟩ := k t a _ d
  obtain ⟨near, cheap⟩ := sharp _ _ (p.paid T e) (p.cash T e) u
  exact ⟨x, trivial, near, p.mono cheap⟩

theorem Ticket.press (k : Ticket T h e X) : Press T h e X := by
  intro fin ε he
  let c := (T.gauge h).cash X
  let t := (c + ε)/ε
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos ((T.gauge h).cash_nonneg X) he) he
  obtain ⟨x, b, p, u⟩ := k ht.le (add_nonneg ht.le ht.le) ε he
  have price : b + t * dist (dot T e x) X ≤ c + ε := by
    have le := fin.bid_le ht.le (le_refl X)
    rw [Cut.dist_eq_gap, Cut.gap_def, Cut.gap_def, inf_comm]
    rw [Cut.gap_def] at u
    unfold c
    linear_combination u + le
  refine ⟨x, trivial, ?_, p.mono
    ((le_add_of_nonneg_right (mul_nonneg ht.le dist_nonneg)).trans price)⟩
  apply le_of_mul_le_mul_left _ ht
  rw [show t * ε = _ from div_mul_cancel₀ _ he.ne']
  exact (le_add_of_nonneg_left p.nonneg).trans price

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
