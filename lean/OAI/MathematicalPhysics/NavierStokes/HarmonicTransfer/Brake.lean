module

public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Braking before a seam

One recipe for our long-flight and pre-emission time freezes, handoff
retimings, and cutoffs. In each case we cut off on the same scale as the
time itself. We can keep evaluating certain inputs even after their
natural time range ends (`clock`) and transition away on intervals just
half a percent wide (`fade`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

/-- Right endpoint of a braking interval on a given scale. -/
structure Brake (r : ℝ) where
  atRest : 𝓡
  neg : atRest < 0
  size : ‖atRest‖ = r

namespace Brake

variable {r : ℝ} (b : Brake r) {t : 𝓡}

include b in
theorem pos : 0 < r := b.size ▸ norm_pos_iff.mpr (ne_of_lt b.neg)

/-- Cutoff, going from one to zero. -/
def fade (t : 𝓡) := cstep ((200 / b.atRest) * t + -200)

/-- Freeze time at the right endpoint. -/
def clock (t : 𝓡) := b.atRest + b.fade t * (t - b.atRest)

/-- Derivative of the clock. -/
def speed := dirDerivWithin univ 1 b.clock

theorem fade_zero (h : b.atRest ≤ t) : b.fade t = 0 := by
  rw [fade, cstep_zero_of_nonpos]
  rw [← sub_eq_add_neg, sub_nonpos, div_mul_eq_mul_div, div_le_iff_of_neg b.neg]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem fade_one (h : t ≤ 1.005 * b.atRest) : b.fade t = 1 := by
  rw [fade, cstep_one_of_one_le]
  rw [← sub_eq_add_neg, le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff_of_neg b.neg]
  linarith only [h]

theorem react_lt : 1.005 * b.atRest < b.atRest :=
  (mul_lt_mul_of_neg_right (by norm_num : (1 : 𝓡) < 1.005) b.neg).trans_eq (one_mul _)

theorem idle (h : b.atRest ≤ t) : b.clock t = b.atRest := by
  rw [clock, b.fade_zero h, zero_mul, add_zero]

theorem live (h : t ≤ 1.005 * b.atRest) : b.clock t = t := by
  rw [clock, b.fade_one h, one_mul, add_sub_cancel]

theorem le (t) : b.clock t ≤ b.atRest := by
  rcases le_total b.atRest t with h | h
  · exact (b.idle h).le
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (cstep_nonneg _) (sub_nonpos.mpr h))

theorem mem {s : Set 𝓡} (hs : s.OrdConnected) (h : b.atRest ∈ s) (ht : t ∈ s) :
    b.clock t ∈ s := by
  rcases le_total b.atRest t with g | g
  · exact b.idle g ▸ h
  refine hs.out ht h ⟨?_, b.le t⟩
  rw [clock, ← sub_le_iff_le_add']
  simpa only [one_mul, fade] using
    mul_le_mul_of_nonpos_right (cstep_le_one _) (sub_nonpos.mpr g)

theorem speed_one (h : t < 1.005 * b.atRest) : b.speed t = 1 := by
  have e : b.clock =ᶠ[𝓝 t] id := (gt_mem_nhds h).mono fun _ h => b.live h.le
  rw [speed, dirDerivWithin_univ, e.fderiv_eq, fderiv_id]
  rfl

theorem speed_zero (h : b.atRest < t) : b.speed t = 0 := by
  have e : b.clock =ᶠ[𝓝 t] (fun _ => b.atRest) := (lt_mem_nhds h).mono fun _ h => b.idle h.le
  rw [speed, dirDerivWithin_univ, e.fderiv_eq, fderiv_fun_const]
  rfl

theorem regular_fade : Regular b.fade := by
  unfold Regular fade
  fun_prop

theorem reg : Regular b.clock :=
  (RegularOn.const _).add (b.regular_fade.mul (.sub .id (.const _)))

theorem regular_speed : Regular b.speed := b.reg.cd uniqueDiffOn_univ 1

theorem jet_fade (t) : JetBound {v | ‖v‖ ≤ r} b.fade t 1 := by
  refine (cjet_cstep _).comp (.scalar_affine _ _ (by simp) ?_)
  intro v hv
  rw [mem_ofPred_eq, norm_mul, norm_div, norm_ofNat_col, b.size, one_div]
  exact (inv_mul_le_one₀ b.pos).mpr hv

theorem jet (h : ‖t‖ ≤ r) : JetBound {v | ‖v‖ ≤ r} b.clock t r :=
  ((JetBound.const _).add
    ((b.jet_fade _).mul ((JetBound.id h (fun _ h => h)).sub (.const _)))).mono
      (by rw [one_mul, b.size, max_self, max_self])

theorem size_le (h : t ≤ b.atRest) : r ≤ ‖t‖ := by
  have m := norm_mono (neg_nonneg.mpr b.neg.le) (neg_le_neg h)
  rwa [norm_neg, norm_neg, b.size] at m

theorem norm_clock (h : ‖t‖ ≤ r) : ‖b.clock t‖ = r :=
  le_antisymm (b.jet h).norm (b.size_le (b.le t))

private theorem jet_dirDerivWithin {f : 𝓡 → 𝓡} (hr : 0 < r) (h : JetBound {v | ‖v‖ ≤ r} f t r)
    (v : 𝓡) : JetBound {v | ‖v‖ ≤ r} (dirDerivWithin univ v f) t ‖v‖ := by
  simpa only [div_self hr.ne', mul_one] using
    h.dirDerivWithin_of_ball_subset hr (fun _ => mem_closedBall_zero_iff.mp) v

theorem jet_speed (h : ‖t‖ ≤ r) : JetBound {v | ‖v‖ ≤ r} b.speed t 1 :=
  (jet_dirDerivWithin b.pos (b.jet h) 1).mono (norm_one.le)

/-- Also for finer caps, the clock maps cap to cap. -/
theorem map (h : ‖t‖ ≤ r) {R : ℝ} (hR : R ≤ r) :
    PositiveOrderJetBound {v | ‖v‖ ≤ R} b.clock t {v | ‖v‖ ≤ R} := by
  refine ⟨(b.jet h).reg, ?_⟩
  rintro (_ | ⟨v, vs⟩) hv hn
  · exact (hn rfl).elim
  simp only [List.forall_mem_cons, mem_ofPred_eq] at hv ⊢
  exact (jet_dirDerivWithin b.pos
    ((b.jet h).cds vs fun w hw => (hv.2 w hw).trans hR) v).norm.trans hv.1

end Brake
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
