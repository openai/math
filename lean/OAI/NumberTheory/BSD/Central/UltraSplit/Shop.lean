module

public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.Central.UltraSplit.Core

open OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.UltraSplit

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I} {b : D.Story}

public theorem mapsSplit {K : Type*} [Group K] [MeasurableSpace K]
    (h : b.old.UltraSplit K) (f : E.Flashback b) :
    E.old.MapsSplit K :=
  h.maps f.ultra_PM E.ultra_PN f.sqm f.monoidal_sqm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.UltraSplit
