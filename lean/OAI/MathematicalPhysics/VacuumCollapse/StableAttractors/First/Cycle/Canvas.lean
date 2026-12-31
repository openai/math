module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleCanvas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts.SolveCapture
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Canvas

set_option autoImplicit false

/-!
# Completeness above the Sobolev threshold

For Bochner integration of turned responses. Bounded sequences have
pointwise ultra-limits (even local convergence with regularity loss),
and our norm is lower semicontinuous for these limits, giving completeness.
-/

open scoped Accelerate FastAdditive FastGear
open Gear Filter Topology

variable {p : ℕ} (hp : 4 < p)
include hp

private lemma bound_limit {u : ℋ Frame} {u₀ : Frame} (h : Freeze 0 u u₀)
    {r : ℝ} (b : Ev (Bd 1 p u r)) :
    Bd 1 p u₀ r :=
  bd_iff.mpr ⟨h.reg₀.rep, fun i =>
    DSS.bd_of_pointwise Nat.one_pos ((Thin.half i).trans_lt (by exact_mod_cast hp))
      (b.mono fun a => a.tap i) tendsto_const_nhds
      (fun x hx => (h.tap i x hx _ tendsto_const_nhds).val)⟩

private lemma limit {u : ℋ (Canvas p)} {r : ℝ} (b : Ev (‖u‖ ≤ r)) :
    ∃ v : Canvas p, Freeze 0 u.frame v.frame := by
  have bd : Ev (Bd 1 p u.frame r) := by
    evt [b]
    exact ⟨u.has, b⟩
  obtain ⟨v, h⟩ := Lifts.capture (n := 0) (by simpa using hp) (Ev.all u.has)
    (fun i => ⟨r, bd.mono fun a => a.strip_le Nat.one_pos i⟩)
  refine ⟨⟨v, (bound_limit hp h bd).has, ?_, ?_⟩, h⟩
  · intro t pos
    exact (h.rescale tendsto_const_nhds pos).uniq
      (h.congr (Ev.all (u.css t pos).symm))
  · have cs := h.stress.cv_field
    refine ⟨⟨Met.Symm.closed.mem_of_tendsto h.metric.cv_field (Ev.all u.adm.2.2.1.1),
      Met.Symm.closed.mem_of_tendsto cs (Ev.all u.adm.2.2.1.2.sym), ?_, nofun⟩, nofun⟩
    intro x hx
    apply Ev.const_iff.mp
    evt [(tendsto_pi_nhds.mp cs x).eventually (eventually_ne_nhds hx)] with z
    exact u.adm.2.2.1.2.supp z

public theorem complete : CompleteSpace (Canvas p) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨r, hr⟩ := hu.isBounded_range.exists_norm_le
  obtain ⟨v, h⟩ := limit hp (Ev.all (hr _ ⟨Cur.n, rfl⟩))
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε pos => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos pos)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self pos)⟩
  rw [dist_eq_norm]
  have big : 4 + ((0:ℕ):ℝ) < p := by simpa using hp
  refine (bound_limit hp ((u n).has.c big |>.freeze |>.sub h) ?_).2
  evt [Ev.le_n N] with m
  exact ⟨(u n).has.sub (u _).has, (dist_eq_norm ..).symm.trans_le (hN n hn _ m).le⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Canvas
