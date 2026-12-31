module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Panel.Window
public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.SameAPI

/-! Enlarge Lie quotients to prepare the kernel. -/

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

public class Enrichment : Prop where
  enrich {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T1Space Γ] (G : Roof Γ)
    [ConnectedSpace G.ker] : Tilt G.ker → ∀ X : URep G, ∃ v : Panel G, ∃ _ : IsLie v.K.ker,
      Prepared v.K ∧ v.f.ker ≤ X.ρ.ker

end OAI.NumberTheory.Langlands.BlochKato.GCC
