module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ScalarMesh.MeshBridge
import OAI.NumberTheory.Langlands.Degree.DegreeRefine

/-! Closure for the real-chart energy theorem. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
universe u

theorem EnergyTheory.proved : EnergyTheory.{u} := by
  have : ScalarMesh.{u} := ScalarMesh.of_degree (by
    intro L _ _ _ D hd ε h
    obtain ⟨n,C,hC,-,le⟩ := D.exists_refinement hd h
    exact ⟨n,C,hC, by linarith⟩)
  exact EnergyTheory.of_mesh

