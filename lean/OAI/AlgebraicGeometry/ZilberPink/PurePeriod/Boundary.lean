module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DeligneFrames
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorMonodromyBuild

/-!
# Good frames at boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}

lemma SNCChart.del [DecidableEq I] (h : C.SNCChart z b x) :
    ∃ e N, C.BoundaryFrame e x ∧ C.ConstantLog z b e N x := by
  obtain ⟨a,m,⟨g⟩⟩ := h.exists_vortex
  exact ⟨_,_,g.boundaryFrame,g.log_residue (fun i hi => ((m i).mp hi).1)⟩

lemma adaptedFrame (C : SNCModel V) (x) : ∃ e, C.AdaptedBoundaryFrame e x := by
  classical
  obtain ⟨_,_,_,_,h⟩ := C.exists_sncChart x
  obtain ⟨_,-,⟨g⟩⟩ := h.exists_vortex
  exact ⟨_,g.lit⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
