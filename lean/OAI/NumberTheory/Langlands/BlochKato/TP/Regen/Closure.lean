module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.RegenAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Release
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.SignalTurn
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.SignalMelt
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Response
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Neon

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale Studio.Fabric

public theorem regenAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [PaletteAPI K] [ForestTheorem] :
    RegenAPI K := by
  intro R A h b G g m C bal ch ag I Q π many D ι _ _ _ _ S w wt breeze p _ gp gx rp rx calm
  obtain ⟨q, r, s⟩ := Splinters.exists_of_many many
  refine recoil s (breeze.coef s.tick) A.panel_ok (b.nation p I) rp rx ?_
  intro x
  have ret := b.returns _ (signal_ok h m p x bal)
  refine ⟨_, (dime K x).cost_nonneg I, (dime K x).laid _, dime_pay x I,
    ret.BridgeOp I, ret.POp I, ret.XOp I, ?_, signal_melt h Q b ch ag ret s,
    signal_circuit h Q bal ret b⟩
  exact ⟨ret.p_square _ _, ret.x_square _ _, ret.bridge_stirs _ _, ret.p_stirs _,
    ret.x_stirs _ _, (calm _ ret).1, (calm _ ret).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
