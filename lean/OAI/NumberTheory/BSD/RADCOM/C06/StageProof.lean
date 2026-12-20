module
public import OAI.NumberTheory.BSD.RADCOM.C06.Stage
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Service
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputTask
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale

namespace OAI.NumberTheory.BSD.RADCOM.C06

public theorem stage [Sheet.UPTheory] [Coh.NSatTheory]
    [C05.CouplingInputTheory] [Transfer.Service] [PacketRF.VMarkSeed]
    [Paired.Theory] [SplittingTheory] [Ori.Orientation] :
    Stage where
  build T _ _ _ W P _ _ _ _ _ _ _ sep input := by
    obtain ⟨_, sep⟩ := sep
    have := C05.CouplingInputTheory.input T
    have := Coh.NSatTheory.sat W
    have := SplittingTheory.splitting W
    constructor
    · apply Ori.Orientation.tests
      refine Paired.Theory.seed T W P (fun h => (input h).1) ?_
      intro h y _ hy
      obtain ⟨good, K, q, hK, hq⟩ := input h
      obtain ⟨a,m,f,mk⟩ := Transfer.Service.lift T good sep hq .M y hy
      exact ⟨K,a.vmark y m,hK, f.vmark_strong mk⟩
    · obtain ⟨good, K, q, hK, hq⟩ := input .E
      exact ⟨K,hK,fun s _ => Transfer.Service.lift T good sep hq .E s⟩

end OAI.NumberTheory.BSD.RADCOM.C06
