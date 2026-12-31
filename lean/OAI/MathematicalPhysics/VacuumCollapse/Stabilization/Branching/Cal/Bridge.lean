module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Physical bridge

Dwelling requires regularity in the full vacuum mode.
-/

set_option autoImplicit false
public section

open SmoothBranching

open Filter SmoothBranching.Geometry Branching.Cyl SmoothBranching.Cyl

variable [SiteCore]

class SiteBridge : Prop where
  dwells_iff {φ : Farm} {r : ℝ} {s : Shell} :
    Dwells φ r s ↔ Header φ r s ∧ Render.Reg (cutAll r) s.p s.g
  dwells_reach {φ : Farm} {r r' : ℝ} {s : Shell} :
    Dwells φ r s → 0.193 ≤ r' → r' ≤ 0.202 → Dwells φ r' s
  dwells_rev {φ : Farm} {r : ℝ} {s : Shell} :
    Dwells φ r s → Dwells φ r s.rev
  dwells_rep {φ : Farm} {r : ℝ} {s : Shell} {n : ℕ} :
    Dwells φ r s → 0 < n → Dwells φ r (s.rep n)
  dwells_strong {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Dwells φ r s₀ → StrongShell φ l s s₀ →
    ∀ᶠ i in l, Render.Vac (cutAll r) (s i).g → Dwells φ r (s i)

export SiteBridge (dwells_iff)

variable [SiteBridge] {φ : Farm} {r r' : ℝ} {s : Shell}

namespace Dwells

alias reach := SiteBridge.dwells_reach
alias rev := SiteBridge.dwells_rev
alias rep := SiteBridge.dwells_rep
alias strong := SiteBridge.dwells_strong

theorem of_reg (h : Header φ r s) (hg : Render.Reg (cutAll r) s.p s.g) : Dwells φ r s :=
  dwells_iff.mpr ⟨h, hg⟩

theorem reg (h : Dwells φ r s) : Render.Reg (cutAll r) s.p s.g :=
  (dwells_iff.mp h).2

theorem vac (h : Dwells φ r s) : Render.Vac (cutAll r) s.g :=
  h.reg.vac

theorem mono (h : Dwells φ r s) (hl : 0.193 ≤ r') (hr : r' ≤ r) : Dwells φ r' s :=
  h.reach hl (hr.trans h.header.r_hi)

end Dwells

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
