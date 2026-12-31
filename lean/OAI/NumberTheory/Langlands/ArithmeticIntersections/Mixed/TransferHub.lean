module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferLane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferTight

/-!
# Transfer of hub validity across passages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Topology

variable [LimitSpecAPI]
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A K B L} (e : Palettes.Reaches p A K B L)
  {X : ∀ i, (R i).Bundle} {Y : S.Bundle}

include e

theorem Palettes.Reaches.win_sp {b : Bridge p X Y} {x y} (hc : b.Cut x y) (ht : Tight U X x)
    {F} (hF : F ∈ L) {v} (q : PlaceBridge p (fun i => (A i F).place v) ((B F).place v)) (u t) :
    q.win b u t (fun i => (A i F).sp v u t (X i) (x i)) = (B F).sp v u t Y y :=
  letI : ∀ i, ((A i F).spec v).Good := fun i => (e.also i).spec hF v
  letI := e.tgt.spec hF v
  LimitSpecAPI.tight q (fun i => (A i F).spec v) ((B F).spec v) b hc ht u t

variable [WindowAPI]

private def bridgeLane (r : ℝ) (b : Bridge p X Y) :
    Lane U.f (fun _ => r) r A B L X Y where
  Cut x y := b.Cut x y ∧ Tight U X x
  eq h k g := (h.1.congr g).unique k.1
  sup h k j g := (h.1.congr g).unique (k.1.sup j.1)
  rank h g := tendsto_nhds_unique h.1.tendsto_rk (tendsto_const_nhds.congr' (EventuallyEq.symm g))
  lower _ h := h.1.le_d
  sp h k hF v u t := by
    obtain ⟨q⟩ := e.place hF v
    rw [← e.win_sp h.1 h.2 hF q, ← e.win_sp k.1 k.2 hF q]
    exact (WindowAPI.laws q b u t).le
  meet {x y z a F} h k hF v u t := by
    obtain ⟨q⟩ := e.place hF v
    have hm : Tendsto (fun i => meetLen (A i F) (X i) v u t (x i) (z i)) U.f
        (𝓝 (meetLen (B F) Y v u t y a)) := by
      unfold meetLen
      rw [← e.win_sp h.1 h.2 hF q, ← e.win_sp k.1 k.2 hF q, ← (WindowAPI.laws q b u t).inf]
      exact (WindowAPI.laws q b u t).len _
    exact ⟨fun _ => ge_of_tendsto hm, fun _ => le_of_tendsto hm⟩

theorem hub_transfer : HubTransfer p A K B L where
  controlled := hub_controlled e
  traced := hub_traced e
  works {r _ _ _ b} h k :=
    (bridgeLane e r b).works h (fun hF => e.fields hF) e.tgt.bot
      h.exists.choose_spec.mult_nonneg (b.neutral (h.mono fun _ hi => hi.neutral))
      (tendsto_nhds_unique b.tendsto_rank
        (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.rank.symm)))
      (fun hj => ⟨k.L hj, (hub_controlled e h).2.1 _ hj⟩)
      (fun hF f => ⟨k.slot hF f, (hub_controlled e h).2.2 _ hF f⟩)

omit e in
theorem hubTransferAPI : HubTransferAPI where
  transfer g := hub_transfer g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
