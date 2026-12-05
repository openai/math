module

public import OAI.DifferentialTopology.ChartCompatibleRetracts
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-! The extended charts of a compact Hausdorff smooth manifold give a smooth neighborhood retraction of the same dimension. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

def extendedChart (x : X) : SmoothChart X :=
 SmoothChart.mk E {
   toPartialEquiv := extChartAt I x
   open_source := isOpen_extChartAt_source _
   open_target := isOpen_extChartAt_target _
   continuousOn_toFun := continuousOn_extChartAt _
   continuousOn_invFun := continuousOn_extChartAt_symm _ }

theorem exists_retract_of_manifold [CompactSpace X] [T2Space X] [IsManifold I ∞ X] :
  ∃ _g : SmoothRetract X, HasDimension X (finrank ℝ E) ∧ ∀ x : X, (extendedChart I x).IsSmooth := by
 have m (x : X) : x ∈ (extendedChart I x).domain := mem_extChartAt_source (I := I) x
 let A : Set (SmoothChart X) := range (extendedChart I)
 have c (x y : X) : (extendedChart I x).Compatible (extendedChart I y) := by
   intro z h
   let L := (extendedChart I x).chart.symm.trans (extendedChart I y).chart
   have v : (extendedChart I x).chartMap z ∈ L.source :=
     ⟨(extChartAt I x).map_source h.1, by
       change (extChartAt I x).symm (extChartAt I x z) ∈ (extChartAt I y).source
       rw [(extChartAt I x).left_inv h.1]; exact h.2⟩
   exact SmoothAt.of_contDiffOn (E := E) (F := E) (contDiffOn_ext_coord_change (I := I) y x) (L.open_source.mem_nhds v)

 obtain ⟨g, h⟩ := SmoothChart.exists_compatible_retract A (fun x => ⟨_, mem_range_self _, m x⟩)
   (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact c x y)
 have t (x : X) := h (extendedChart I x) (mem_range_self _)
 refine ⟨g, fun x => ?_, t⟩
 exact ((t x _ (m x)).localDiffeoAt.same).trans (localDim_eq_finrank (E := E) _)

end DifferentialTopology

end

end

end OAI
