module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Vacuum regions

`g.RicciFlat k U` asserts vacuum (including regularity) on U.
`g.Vacuum k U` adds connectedness, for a whole vacuum spacetime.
Use with k ≥ 2.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace Lor

variable {M : Mfd 4}

structure RicciFlat (g : Lor M) (k : ℕ∞ω) (U : Set M) : Prop extends g.Regular k U where
  ricci : ∀ x ∈ U, M.ricci g.mat x = 0

structure Vacuum (g : Lor M) (k : ℕ∞ω) (U : Set M) : Prop extends g.RicciFlat k U where
  connected : IsConnected U

end Lor

namespace Region
variable (X : Region)

abbrev RicciFlat (k : ℕ∞ω) : Prop := X.g.RicciFlat k X.U

abbrev Vacuum (k : ℕ∞ω) : Prop := X.g.Vacuum k X.U

end Region

namespace Lor
variable {M : Mfd 4} {g g' : Lor M} {k k' : ℕ∞ω} {U U' : Set M}

theorem RicciFlat.of_le (hg : g.RicciFlat k U) (hk : k' ≤ k) : g.RicciFlat k' U :=
  ⟨hg.toRegular.of_le hk, hg.ricci⟩

theorem RicciFlat.two (hg : g.RicciFlat ∞ U) : g.RicciFlat 2 U :=
  ⟨hg.toRegular.two, hg.ricci⟩

theorem RicciFlat.mono (hg : g.RicciFlat k U) (ho : IsOpen U') (h : U' ⊆ U) :
    g.RicciFlat k U' :=
  ⟨hg.toRegular.mono ho h, fun x hx => hg.ricci x (h hx)⟩

theorem ricciFlat_of_locally (hr : Reg M 2) (ho : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ g.RicciFlat k V) :
    g.RicciFlat k U where
  toRegular := regular_of_locally hr ho fun x hx => by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V, hxV, hV.toRegular⟩
  ricci x hx := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact hV.ricci x hxV

theorem Vacuum.of_le (hg : g.Vacuum k U) (hk : k' ≤ k) : g.Vacuum k' U :=
  ⟨hg.toRicciFlat.of_le hk, hg.connected⟩

theorem Vacuum.two (hg : g.Vacuum ∞ U) : g.Vacuum 2 U :=
  ⟨hg.toRicciFlat.two, hg.connected⟩

theorem Vacuum.mono (hg : g.Vacuum k U) (ho : IsOpen U') (h : U' ⊆ U) (hc : IsConnected U') :
    g.Vacuum k U' :=
  ⟨hg.toRicciFlat.mono ho h, hc⟩

theorem Vacuum.nonempty (hg : g.Vacuum k U) : U.Nonempty := hg.connected.nonempty

theorem vacuum_of_locally (ho : IsOpen U) (hc : IsConnected U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ g.Vacuum k V) :
    g.Vacuum k U := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨_, _, hV⟩ := h x hx
  refine ⟨ricciFlat_of_locally hV.reg₂ ho ?_, hc⟩
  intro y hy
  obtain ⟨V, hyV, hV⟩ := h y hy
  exact ⟨V, hyV, hV.toRicciFlat⟩

end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
