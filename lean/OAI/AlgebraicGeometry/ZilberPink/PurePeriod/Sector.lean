module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCChart
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Slit
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorEstimates
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorMonodromyBuild

/-!
# Small lifts on sectors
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

lemma map_above (C : SNCModel V) (x : C.T) :
    map C.p (C.above x) = 𝓝[range C.u] x := by
  rw [above, map_comap, range_p]
  rfl

lemma SNCChart.sector (h : C.SNCChart z b x) (σ : I → Bool) :
    ∃ f : C.T → s.D, Soft (𝓝[range C.u] x) (fun y => depth b (z y))
        (fun y => s.radius (f y)) ∧
      ∀ᶠ y in 𝓝[range C.u] x, C.p (f y) = y ∧ (z y ∈ slitSector b σ → HolAt f y) := by
  classical
  obtain ⟨a,m,⟨g⟩⟩ := h.exists_vortex
  have ha : a ⊆ b := fun i hi => ((m i).mp hi).1
  rw [← map_above]
  refine ⟨fun y => g.t.f (g.log σ y), Soft.map_iff.mpr ((g.lift_radius σ).trans ?_), eventually_map.mpr ?_⟩
  · exact soft_depth.mpr (fun i hi => (soft_depth.mp Soft.self) i (ha hi))
  · filter_upwards [g.lift,(C.tendsto_above _).eventually g.hol_log] with d hd he
    exact ⟨(hd σ).2.1, fun hs =>
      (g.t.hol _ (hd σ).1).comp (he σ (fun i hi => hs i (ha hi)))⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
