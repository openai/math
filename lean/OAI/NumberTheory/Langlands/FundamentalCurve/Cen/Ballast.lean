module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Singleton
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Rate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cost
public import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Shuttle kernel as ballast at a predictable slope

`Cost` ensures most of the kernel rank sits in the profitable prefix
by width mass + δ; cost zero makes the kernel a flat tensor factor exactly.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

/-- Seat with excess t, ready for a kernel of the reverse profile. -/
abbrev float (M : Source s) (P : LProfile G) (t : ℝ) :=
  M.seat (t + P.moment)

/-- Its kernel. -/
abbrev ballast (M : Source s) (P : LProfile G) (t : ℝ) (z : TimeGroup G) :=
  (float M P t).kernel (P.rev.right z)

namespace Ballast

variable (M : Source s) (P : LProfile G) (t : ℝ) (z : TimeGroup G)

lemma rank :
    rk (ballast M P t z) = M.k.mult * max t 0 := by
  rw [ballast, Slot.rk_kernel, LProfile.mass_right, LProfile.mass_rev]
  rw [show (float M P t).w - P.moment = t from add_sub_cancel_right ..]

lemma strike :
    cap z (float M P t).space (ballast M P t z) P.mass = 0 := by
  rw [ballast, Slot.cap_kernel_right, ← P.moment_rev]
  exact Slot.capacity_moment ..

variable {M P t} {e : ℝ}

lemma lower (h : Cost M P e) (ht : 0 < t) (w : ℝ) :
    M.k.mult * (t * (w - P.mass) - e) ≤
      cap z (float M P t).space (ballast M P t z) w := by
  let u := float M P t
  have hu : 0 ≤ u.w := add_nonneg ht.le P.moment_nonneg
  have hd : dModel M P.rev t e ≤ u.space.d (u.kernel P.rev) := by
    have d := h _ ht
    unfold dKernel at d
    rw [LProfile.mass_rev] at d
    unfold Slot.kernel Slot.space Slot.room
    rw [Slot.paid_eq _ hu]
    exact d
  rw [ballast, Slot.cap_kernel_right]
  refine le_trans ?_ (u.space.degree.le_capacity w le_rfl hd)
  rw [u.rk_kernel, LProfile.moment_rev, LProfile.mass_rev,
    show u.w - P.moment = t from add_sub_cancel_right .., max_eq_left ht.le]
  change _ ≤ _ + w * (M.k.mult * t)
  exact le_of_eq (by ring)

lemma lead_rank (h : Cost M P e) (ht : 0 < t) {δ : ℝ} (hd : 0 < δ) :
    M.k.mult * (t - e / δ) ≤
      rk (lead z (float M P t).space (ballast M P t z) (P.mass + δ)) := by
  have r := lead_bound z (float M P t).space (ballast M P t z) (P.mass + δ) δ
  rw [add_sub_cancel_right, strike, sub_zero] at r
  apply (mul_le_mul_iff_right₀ hd).mp
  refine le_trans ?_ ((lower z h ht _).trans r)
  rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hd.ne', add_sub_cancel_left, mul_comm δ t]

variable (t)
variable [ChargeTensorAPI]

lemma flat (h : Cost M P 0) (A : R.Bundle) (X : A.Cut) (w : ℝ) :
    cap z (A.tensor (float M P t).space) (X.tensor (ballast M P t z)) (w + P.mass) =
      (M.k.mult * max t 0) * cap z A X w := by
  let B := (float M P t).space
  let Y := ballast M P t z
  have hc : B.degree.capacity Y (scale z * P.mass) = 0 :=
    (div_eq_zero_iff.mp (strike M P t z)).resolve_right (scale_pos z).ne'
  have hr : rk Y = _ := rank M P t z
  have hd : B.d Y = ↑(-(scale z * P.mass * rk Y)) := by
    apply le_antisymm
    · simpa [hc] using B.degree.le_capacity_sub Y (scale z * P.mass)
    refine ge_of_tendsto' (B.degree.tendsto_capacity_sub Y) fun v => EReal.coe_le_coe ?_
    rw [hr]
    rcases le_or_gt t 0 with ht|ht
    · simpa [max_eq_right ht] using B.degree.capacity_nonneg Y v
    rw [max_eq_left ht.le]
    have g : _ ≤ scale z * cap z B Y (v / scale z) :=
      mul_le_mul_of_nonneg_left (lower z h ht _) (scale_pos z).le
    rw [cap, mul_div_cancel₀ _ (scale_pos z).ne', mul_div_cancel₀ _ (scale_pos z).ne'] at g
    linarith only [g, congrArg (fun x => M.k.mult * t * x)
      (mul_div_cancel₀ v (scale_pos z).ne')]
  change cap z (A.tensor B) (X.tensor Y) _ = _
  rw [cap, VTape.capacity_tensor_flat X hc hd, mul_add, add_sub_cancel_right,
    hr, mul_div_assoc]
  rfl

end Ballast

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
