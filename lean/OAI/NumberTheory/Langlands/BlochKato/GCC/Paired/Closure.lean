module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.BlochKato.GCC.Patch
import OAI.NumberTheory.Langlands.BlochKato.GCC.SameProof
import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Closure
import OAI.NumberTheory.Langlands.BlochKato.GCC.ReedProof

/-! # Compact comparison by patching prepared windows -/

set_option autoImplicit false
open Topology TopologicalSpace Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

public theorem Paired.aligned
    [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [SecondCountableTopology Γ]
    {G P : Roof Γ} [ConnectedSpace G.ker] [ConnectedSpace P.ker]
    {r : G → P → Prop}
    (h : Paired G P r)
    (many : {U : Subgroup Γ | ∃ hu : IsOpen (U : Set Γ),
      U.index = 2 ∧ Tate U ∧ Tilt (G.sub U hu).ker}.Infinite) :
    Aligned G P r := by
  have := Weave.klv
  have := same
  have := Weave.fundamental
  have := enrichment
  refine h.patch_sub _ many ?_ ?_
  · rintro _ ⟨_, idx, _⟩
    exact idx
  rintro U ⟨hu, _, t, tilt⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hu).isCompact
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (↥(U : Set Γ)))
  have := G.connected_sub_ker hu
  have := P.connected_sub_ker hu
  refine ⟨hu, (h.sub hu).patch_window ?_⟩
  intro X
  obtain ⟨w, _, prep, le⟩ := Enrichment.enrich _ tilt X
  obtain ⟨u, _, kernel⟩ := w.partner (h.sub hu)
  have := w.connected
  have := u.connected
  exact ⟨w, u, le, Same.align _ _ t prep _ (Panel.paired (h.sub hu) kernel)⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
