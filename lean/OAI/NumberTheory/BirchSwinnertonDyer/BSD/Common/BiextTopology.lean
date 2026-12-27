module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext
variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {G H : GS R} (P : Biext G H) (f : R →+* S)

/-- Topology on frames, via the associated scheme. As for point topology,
use with a fixed presentation; the same underlying type may be presented
in multiple ways with potentially different topologies.
Open the scope `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic` to use. -/
@[instance_reducible]
def pointTopology : TopologicalSpace (P.obj f).E :=
  P.space.pointTopology f

end Biext

namespace Analytic
attribute [scoped instance] Biext.pointTopology
end Analytic

open scoped Analytic

namespace Biext
variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {G H : GS R} (P : Biext G H) (f : R →+* S)

theorem continuous_fst : Continuous (P.obj f).fst := P.fst.continuous_app f

theorem continuous_snd : Continuous (P.obj f).snd := P.snd.continuous_app f

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
