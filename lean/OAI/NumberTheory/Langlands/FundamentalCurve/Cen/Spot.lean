module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Pearl
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.SpotAPI

/-!
# Proof of tiny projection identity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

namespace Pearl

variable {x : Slot s} {ε : ℝ} {F : LProfile G}
    (h : Pearl x x.w ε F) (z : TimeGroup G)

include h
lemma fee :
    cap z x.space (spotKernel x F z) F.mass ≤ ε * (x.mu * F.mass) := by
  have hr := (abs_le.mp (abs_cap_sub z x.space (spotKernel x F z)
    F.mass F.moment)).2
  unfold spotKernel at hr
  rw [x.cap_kernel_right _ _ F.moment, x.capacity_moment, sub_zero,
    x.rank, x.paid_eq (h.pos.le.trans h.fits)] at hr
  refine hr.trans ?_
  rw [mul_left_comm, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h.moment x.mu_pos.le

lemma dev_sub :
    (h.rat z).quotBundle.dAbs (scale z * (x.w - F.mass)) / scale z ≤
      2 * (ε * (x.mu * F.mass)) := by
  let D := (h.rat z).quotBundle
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h.dev z) le_rfl)
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀' (scale_pos _)]
  refine (abs_le.mp (D.dAbs_lipschitz _ _)).2.trans ?_
  have s : (x.w - F.mass) - x.w = -F.mass := by ring
  rw [← mul_sub, s, abs_mul, abs_neg, abs_of_pos h.pos, abs_of_pos (scale_pos _),
    show D.rank = _ from h.rank z, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.tiny
    (mul_nonneg x.mu_pos.le h.pos.le)) (scale_pos _).le

variable [ChargeTensorAPI]

lemma spot_bound (A : R.Bundle) (ha : A.Neutral) (Y : A.Cut) :
    |cap z (A.tensor x.space) (Y.boxPlus (spotKernel x F z)) F.mass /
        (x.mu * F.mass) - cap z A Y x.w| ≤ 4 * ε * A.rank := by
  have hw := h.pos.le.trans h.fits
  have hp : 0 < x.mu * F.mass := mul_pos x.mu_pos h.pos
  have e := box_estimate z ha x.neutral.space Y (h.rat z)
    F.mass x.w hw (h.dev_sub z)
  rw [h.rank, x.rank, x.paid_eq hw] at e
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor
  · linarith only [e.1]
  · linarith only [e.2, mul_le_mul_of_nonneg_left (h.fee z) (rank_nn A),
      mul_nonneg (rank_nn A) (mul_nonneg (h.pos.le.trans h.tiny) hp.le)]

end Pearl

/-- Required law of `SpotAPI`. -/
lemma spot_aux [ChargeTensorAPI] [FocusSlopeAPI]
    (hs : s.OptimizerLaws) (x : Slot s) (hx : 0 < x.w)
    {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ F : LProfile G, F.Tiny U c ∧ 0 < F.mass ∧
      ∀ (z : TimeGroup G) (A : R.Bundle) (_ : A.Neutral) (Y : A.Cut),
        |cap z (A.tensor x.space) (Y.boxPlus (x.kernel (F.right z))) F.mass /
            (x.mu * F.mass) -
          cap z A Y x.w| ≤ ε * A.rank := by
  obtain ⟨F,ht,h⟩ := exists_pearl hs x hx (ε := ε / 4) (by positivity) hU hc
  refine ⟨F,ht,h.pos, fun z A ha Y => (h.spot_bound z A ha Y).trans ?_⟩
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
