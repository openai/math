module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModel

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

/-- The ProjectiveModel (projective embedding) of a SNCModel. -/
def projModel (C : SNCModel V) : ProjectiveModel C.T C.ι where
  j := C.j
  smooth := C.smooth
  closedImm := C.closedImm

end SNCModel

scoped instance {s : PureDomain} {V : PeriodQuotient s} (C : SNCModel V) : CManifold C.T where
  exists_dim x := by
    obtain ⟨_,_,z,_,h⟩ := C.snc x
    exact ⟨_,h.coord.holIsoAt.hasDim_iff.mpr (hasDim_cdim (z x))⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
