module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ReflectProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PoweredProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationFixed

/-!
# Power-copy condition for literal return stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith First

variable [HaveTiltTrick] [HaveGroupingKit] [HaveCanSpec] [HaveHorizonFrob]
variable [Epoch.LiftWireAPI]

theorem retract_stage_power (D : Base) [D.Regular] [Full D.R] [Trimmed D.R] [D.R.DiagRet] :
    StagePower D := by
  intro K x s w hw hx hs
  have : Ambient D.R := HaveTiltTrick.ambient
    (fun n => D.prime (Infinite.natEmbedding _ n))
    (fun _ _ h => D.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e)))
  have p : Probe D.R := probe_of_retract D.R (fun v hv =>
    ⟨_, (hs.holds hv.le).neutral, (hs.holds hv.le).rank.trans (one_mul _)⟩)
  exact Probe.power D p hw hx hs

theorem literal_stage_power [LimitRetAPI]
    {B D : Base} [B.Valid] [D.Regular] [Full D.R] [Trimmed D.R]
    {r : Base.Relay dockU (fun _ => B) D} (h : LiteralPower r) :
    StagePower D := by
  obtain ⟨L,s,p,_⟩ := h
  have := LimitRetAPI.diagRet p
  intro _ _ _ _ hw hx hs
  exact retract_stage_power D hw hx hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
