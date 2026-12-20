module

public import OAI.NumberTheory.EllipticRank.Ambient.Production

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits

open Spectrum

abbrev Scenery.wf (s : Scenery) := Wind.frame s.chart

def Scenery.ink (s : Scenery) : FQ.Book s.theater.clock :=
  fun _ l => WLabel.F l = s.wf

/-- Book covers every cell at our chart. -/
def Production.Inked (s : Production) :=
  ∀ v l, s.ink v l → s.book v l

end OAI.NumberTheory.EllipticRank.Casting
