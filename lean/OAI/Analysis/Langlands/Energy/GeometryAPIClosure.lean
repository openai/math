module

public import OAI.Analysis.Langlands.Energy.MeshAPI
public import OAI.Analysis.Langlands.Energy.SizedAPI.Sized
import OAI.Analysis.Langlands.Energy.Cubing.Trim
import OAI.Analysis.Langlands.Energy.Cubing.Thin

/-! Closure: compact Lie meshes by shifted cubes. -/

namespace OAI.Analysis.Langlands.Energy

public theorem geometryAPI : GeometryAPI := by
  constructor
  intro G _ _ _ _ _
  refine ⟨Cubing.thin G, ?_, Cubing.patch G⟩
  obtain ⟨C, hC, grid⟩ := Cubing.grid G
  exact ⟨C, hC, fun b hb T => (grid b hb T).nonempty⟩

public theorem sizedAPI : SizedAPI := by
  constructor
  intro G _ _ _ _ _
  obtain ⟨C, hC, grid⟩ := Cubing.grid G
  refine ⟨C, hC, fun b hb => ?_⟩
  obtain ⟨g, hg⟩ := grid b hb 1
  exact ⟨g, hg rfl⟩

end OAI.Analysis.Langlands.Energy
