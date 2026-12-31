module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum

/-!
# Vacuum with cosmological constant

`g.Einstein Λ k U` is the analogue of `g.RicciFlat k U` with
`Ric = Λ g`. Use with k ≥ 2. As with `RicciFlat`, does not
assume connectedness.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

variable {M : Mfd 4}

structure Lor.Einstein (g : Lor M) (Λ : ℝ) (k : ℕ∞ω) (U : Set M) : Prop
    extends g.Regular k U where
  ricci : ∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x

abbrev Region.Einstein (X : Region) (Λ : ℝ) (k : ℕ∞ω) : Prop :=
  X.g.Einstein Λ k X.U

namespace Lor

variable {g : Lor M} {Λ : ℝ} {k k' : ℕ∞ω} {U U' : Set M}

theorem einstein_zero : g.Einstein 0 k U ↔ g.RicciFlat k U where
  mp h := ⟨h.toRegular, fun x hx => (h.ricci x hx).trans (zero_smul ..)⟩
  mpr h := ⟨h.toRegular, fun x hx => (h.ricci x hx).trans (zero_smul ..).symm⟩

alias ⟨Einstein.ricciFlat, RicciFlat.einstein⟩ := einstein_zero

theorem Einstein.of_le (hg : g.Einstein Λ k U) (hk : k' ≤ k) : g.Einstein Λ k' U :=
  ⟨hg.toRegular.of_le hk, hg.ricci⟩

theorem Einstein.two (hg : g.Einstein Λ ∞ U) : g.Einstein Λ 2 U :=
  ⟨hg.toRegular.two, hg.ricci⟩

theorem Einstein.mono (hg : g.Einstein Λ k U) (ho : IsOpen U') (h : U' ⊆ U) :
    g.Einstein Λ k U' :=
  ⟨hg.toRegular.mono ho h, fun x hx => hg.ricci x (h hx)⟩

theorem einstein_of_locally (hr : Reg M 2) (ho : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ g.Einstein Λ k V) :
    g.Einstein Λ k U where
  toRegular := regular_of_locally hr ho fun x hx => by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V, hxV, hV.toRegular⟩
  ricci x hx := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact hV.ricci x hxV

end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
