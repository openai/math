module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Steps
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Theory
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room

/-! # QueryService wiring -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

private theorem both [KernelService] [PPTheory] [Room.SignalStep] [Room.RecoveryStep]
    [UPTheory] {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
    {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.limit.Law ∧ r.Seq := by
  have rank := KernelService.rankLaw r.limit
  have pp := PPTheory.law r.limit
  have kern := KernelService.kernelLaw r.limit
  have rk := PPTheory.rank r.limit
  have ll := PPTheory.ll r.limit
  obtain ⟨_, _⟩ := Room.SignalStep.signal hG r
  obtain ⟨seq, star⟩ := Room.RecoveryStep.recovery hG r
  exact ⟨⟨inferInstance, rank, kern, pp, rk, ll, star⟩, seq⟩

public theorem queryService
    [KernelService] [PPTheory] [Room.SignalStep] [Room.RecoveryStep] :
    QueryService where
  law hG _ r _ _ := (both hG r).1
  seq hG _ r _ _ := (both hG r).2

end OAI.NumberTheory.BSD.RADCOM.C10
