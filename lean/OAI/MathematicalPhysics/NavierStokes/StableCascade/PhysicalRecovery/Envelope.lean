module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.SpatialWeight
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Envelope estimates

Simple consequences of the spatial jet and time increment
estimates in `Envelope`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set Filter
open scoped Analysis.VectorCalculus.FastVector Real Topology

namespace WeightedEnvelope

variable {k : ℕ} {r : SpatialWeight} {C : ℝ} {v : ℝ → R3 → R3} {I : Set ℝ}
    (h : WeightedEnvelope k r C v I)
include h

theorem weaken {C'} (le : C ≤ C') :
    WeightedEnvelope k r C' v I where
  jet t ht x := (h.jet t ht x).weaken (div_le_div_of_nonneg_right le (r.pos _).le)
  time hs ht x := (h.time hs ht x).weaken (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (abs_nonneg _)) (pow_nonneg (r.pos _).le _))

theorem curl_continuousOn (hk : 3 ≤ k) (x) : ContinuousOn (fun t => curl (v t) x) I := by
  intro s hs
  have hf : Continuous (fun t => 3 * pdCost 0 1 (r x) * (C * |t - s| / r x ^ 3)) := by
    fun_prop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf.continuousAt.continuousWithinAt.eventually
    (gt_mem_nhds (by simpa using hε)), self_mem_nhdsWithin] with t hnear ht
  have hd t ht := (h.jet t ht x).smooth.differentiableAt (by norm_cast; omega)
  rw [dist_eq_norm, ← curl_op.sub (hd _ ht) (hd _ hs)]
  exact (((h.time hs ht x).order (by omega : 0 + 1 ≤ k - 2)).curl
    (r.pos x)).norm_le.trans_lt hnear

end WeightedEnvelope

namespace Envelope

variable {k : ℕ} {r : Radius} {C : ℝ} {v : ℝ → R3 → R3} {I : Set ℝ}
    (h : Envelope k r C v I)
include h

theorem toWeighted : WeightedEnvelope k r C v I := ⟨h.jet, h.time⟩

theorem weaken {C'} (le : C ≤ C') : Envelope k r C' v I :=
  ⟨(h.toWeighted.weaken le).jet, (h.toWeighted.weaken le).time⟩

theorem curl_continuousOn (hk : 3 ≤ k) (x) : ContinuousOn (fun t => curl (v t) x) I :=
  h.toWeighted.curl_continuousOn hk x

end Envelope

namespace Param

open scoped ContDiff

/-- Cost of an epoch shift, without cap. -/
theorem shift_le (p : Param) {f g : Frame}
    (hl : g.l ≤ f.l / 2) (hc : dist g.c f.c ≤ p.B ^ 3 * f.l) (x) :
    p.B ^ 4 * g.l + dist x g.c ≤ p.B ^ 4 * f.l + dist x f.c := by
  have : p.B ^ 4 * g.l + dist f.c g.c ≤ p.B ^ 4 * f.l := by
    rw [dist_comm]
    pay [p.B_lb, g.pos, hl, hc]
  linear_combination this + dist_triangle x f.c g.c

theorem weight_space (p : Param) (e : Epoch) (x) :
    p.weightRadius e (e.f.space x) = min p.R (e.f.l * p.hill x) := by
  rw [weight_eq, ← dist_eq_norm, Frame.dist_space_center, hill, mul_add, mul_comm _ (p.B ^ 4)]

namespace Trace

variable {p : Param} {ε : ℝ} {v : ℝ → R3 → R3} {e : Epoch} {T : ℝ}
  (h : p.Trace ε v e T) {s t : ℝ}
include h

theorem smooth (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (e.rescale v t) :=
  e.f.smooth_pull (h.lab_smooth ht)

theorem mem (ht : t ∈ Icc 0 T) : e.timeLab t ∈ Icc 0 (e.timeLab T) :=
  Icc_subset_Icc h.nonneg le_rfl (e.timeLab_mem ht)

theorem jet_long (ht : t ∈ Icc 0 T) {x r} (hr : 0 < r)
    (hc : e.f.l * r ≤ p.R) (hx : r ≤ p.hill x) :
    JetBoundAt p.k 1 r (e.rescale v t) x (p.J / r) := by
  have le : e.f.l * r ≤ p.weightRadius e (e.f.space x) := by
    rw [weight_space]
    exact le_min hc (mul_le_mul_of_nonneg_left hx e.f.pos.le)
  exact (e.f.jet_pull ((h.envelope.jet _ (h.mem ht) _).shrink le)).weaken
    (by pay [e.f.pos, hr, le, p.one_le_J])

theorem jet (ht : t ∈ Icc 0 T) {x r} (hr : 0 < r) (hx : r ≤ p.core x) :
    JetBoundAt p.k 1 r (e.rescale v t) x (p.J / r) := by
  rw [core_eq, le_min_iff] at hx
  exact h.jet_long ht hr ((mul_le_of_le_one_left hr.le h.len).trans hx.1) hx.2

theorem time (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {x r} (hr : 0 < r) (hx : r ≤ p.core x) :
    JetBoundAt (p.k - 2) 1 r (e.rescale v t - e.rescale v s) x
      (p.J * |t - s| / r ^ 3) := by
  have le : e.f.l * r ≤ p.weightRadius e (e.f.space x) := by
    rw [core_eq, le_min_iff] at hx
    rw [weight_space]
    exact le_min ((mul_le_of_le_one_left hr.le h.len).trans hx.1)
      (mul_le_mul_of_nonneg_left hx.2 e.f.pos.le)
  rw [Epoch.rescale, Epoch.rescale, ← Frame.pull_sub]
  refine (e.f.jet_pull ((h.envelope.time (h.mem hs) (h.mem ht) _).shrink le)).weaken ?_
  rw [Epoch.timeLab, Epoch.timeLab, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
    abs_of_nonneg (sq_nonneg e.f.l)]
  pay [le, e.f.pos, hr, abs_nonneg (t - s), p.one_le_J]

end Trace
end Param
end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
