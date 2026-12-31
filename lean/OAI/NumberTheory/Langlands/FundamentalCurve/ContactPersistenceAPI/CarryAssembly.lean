module

public import OAI.NumberTheory.Langlands.PrepAssembly
public import OAI.NumberTheory.Langlands.FundamentalCurve.CarryContact
import OAI.NumberTheory.Langlands.ArtinLaw

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith

theorem ContactPersistenceAPI.assemble
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}] [Jet.SetupAPI]
    [SlotsAPI] [HaveTiltTrick] [HaveCanSpec] [TapeMap.PhaseAPI] [ContactTheory] [EvalMPAPI] :
    ContactPersistenceAPI := by
  let : GearTheory := ⟨fun h => h.mechanic.toGear⟩
  exact proveContactPersistenceAPI (fun B _ => ⟨inferInstance,B.valid_P⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve
