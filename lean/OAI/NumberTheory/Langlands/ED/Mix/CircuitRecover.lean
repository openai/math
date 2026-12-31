module

public import OAI.NumberTheory.Langlands.ED.Mix.Circuit
public import OAI.NumberTheory.Langlands.ED.Mix.Patch.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI

/-!
# Soundness for a circuit along a bridge
-/

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {L : Arith} {p : Passage U R L}
  {A B : L.Bundle} {X Y : ∀ i, (R i).Bundle}

private theorem sound {a : Bridge p X A} {x : ∀ i, (X i).Cut} {v : A.Cut} {d : ℝ}
    (h : a.Recover x v) (he : A.d v = d) :
    Patch.Sound U (fun i => ⟨X i, x i⟩) (L.rank v.obj) d where
  rank := h.cut.tendsto_rk
  degree := he ▸ h.degree
  budget ε hε := by
    obtain ⟨n, hn⟩ := h.stable (ε / 2) (by positivity)
    refine ⟨n, ?_⟩
    have hd := h.degree
    rw [he] at hd
    have hb : (d : EReal) < ↑(d + ε / 2) := EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [hn, hd.eventually (gt_mem_nhds hb),
      hd.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
        (show (d : EReal) ≠ ⊥ from EReal.coe_ne_bot d))] with i hi le ne
    refine ⟨le_rfl, Bundle.d_ne_bot.mp ne, ?_⟩
    intro W hW
    apply le_trans (hi W)
    apply le_trans (add_le_add_left le.le _)
    change W ≤ x i at hW
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm, dist_eq_rdist, rdist_of_le hW]
    change _ ≤ d + ε + n * (Ranked.rk (x i) - Ranked.rk W)
    apply le_of_eq
    ring

variable [RelAPI]

private theorem step {a : Bridge p X A} {b : Bridge p Y B}
    {x v r f} (h : a.Recover x v) (hr : a.Lifts b r f)
    (he : IsBundle (f.push (A.sat v)).quot) :
    a.Recover (fun i => x i ⊓ (r i).ker) (v ⊓ (A.map B f).ker) := by
  rw [inf_comm]
  simp_rw [inf_comm (x _)]
  refine (hr.push_ker h ?_).2
  have hp : B.IsSat ((A.map B f).push v) (f.push (A.sat v)) :=
    ⟨by rw [A.fiber_push, h.rat.fiber_sat], he⟩
  have hk := A.rational_ker B f
  rw [hp.d_eq, inf_comm, (h.rat.inf hk).d_eq, h.rat.sat_inf hk, A.sat_ker, h.rat.d_eq,
    ← EReal.coe_add, L.deg_push, sub_add_cancel]

namespace Circuit.Laws

variable {O S M T : L.Bundle} {D : Circuit O S M T} {Z : ∀ i, (R i).Bundle}

public theorem sound_cut (h : D.Laws)
    {a : Bridge p X S} {b : Bridge p Y M} {c : Bridge p Z T}
    {r e g} (hr : a.Lifts b r D.a) (he : b.Lifts b e D.c) (hg : b.Lifts c g D.g) :
    Patch.Sound U (fun i => ⟨Y i, (r i).range ⊓ (e i).ker ⊓ (g i).ker⟩)
      (L.rk D.e.range.obj) (L.deg D.e.range.obj) := by
  rw [← h.rank]
  exact sound (step (step (hr.range_ker h.first_closed).1 he h.first_strict)
    hg h.second_strict) h.degree

end Circuit.Laws
end OAI.NumberTheory.Langlands.ED.Mix
