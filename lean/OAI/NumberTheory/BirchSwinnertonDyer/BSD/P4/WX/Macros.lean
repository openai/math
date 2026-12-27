module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C)

theorem standard : W.station.Standard := by
  exact W.reprintStandard

theorem basic : W.station.Basic := by
  exact W.stampBasic

theorem ports : W.station.Ports := by
  exact W.stampPorts

instance : W.station.Standard := W.standard
instance : W.station.Basic := W.basic
instance : W.station.Ports := W.ports

theorem works_peel (s : Leg.Coat W.b W.I) {x} (hx : W.Valid x) :
    W.station.Works .glob s.fee (s.peel x) := by
  exact (W.peelRender s hx).works

theorem works_wrap (s : Leg.Coat W.b W.I) {x} (hx : W.Valid x) :
    W.station.Works .glob (-s.fee) (s.wrap x) := by
  exact (W.wrapRender s hx).works

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
