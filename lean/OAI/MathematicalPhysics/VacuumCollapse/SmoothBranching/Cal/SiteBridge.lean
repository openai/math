module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access

/-!
# Physical bridge

Cf. Xa, Xf2, Ac–e. Back to the physical stationary solution and access
to anchored geometry, after each step, using only geometry+vacuum and
rank; this also allows recognition at nearby stations where the input
physics is supplied directly (e.g. sols of a modified playback problem).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
public section

open Filter Geometry Cyl

variable [SiteCore]

class SiteBridge : Prop where
  valid_iff {φ : Farm} : φ.Valid ↔ φ.zone.Proper ∧ Sector.Base φ.rho φ.ok φ.locus
  dwells_iff {φ : Farm} {r : ℝ} {s : Shell} :
    Dwells φ r s ↔ Header φ r s ∧ Render.Reg (cut r) s.p s.g
  heart_iff {φ : Farm} {r : ℝ} {s : Shell} :
    Heart φ r s ↔ Dwells φ r s ∧ Qualified φ.zone s.p s.g ∧
      QualifiedAccess φ.zone φ.anchor s.p s.g
  stage {φ : Farm} {r : ℝ} {s : Shell} :
    Dwells φ r s → Stage φ.zone s.p s.g
  dwells_mono {φ : Farm} {r r' : ℝ} {s : Shell} :
    Dwells φ r s → 0.193 ≤ r' → r' ≤ r → Dwells φ r' s
  dwells_rep {φ : Farm} {r : ℝ} {s : Shell} {e} {n : ℕ} :
    Dwells φ r s → (φ.pinned = true → Tangency φ.zone s.p s.g e) → 0 < n → Dwells φ r (s.rep n)
  heart_rep {φ : Farm} {r : ℝ} {s : Shell} {n : ℕ} :
    Heart φ r s → 0 < n → Heart φ r (s.rep n)
  dwells_strong {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Dwells φ r s₀ → StrongShell φ l s s₀ →
    ∀ᶠ i in l, Render.Vac (cut r) (s i).g → Dwells φ r (s i)
  heart_strong {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Heart φ r s₀ → StrongShell φ l s s₀ →
    ∀ᶠ i in l, Render.Vac (cut r) (s i).g → Qualified φ.zone (s i).p (s i).g → Heart φ r (s i)

export SiteBridge (dwells_iff heart_iff)

namespace Farm
export SiteBridge (valid_iff)
end Farm

variable [SiteBridge] {φ : Farm} {r r' : ℝ} {s : Shell}

theorem Farm.Valid.proper (h : φ.Valid) : φ.zone.Proper :=
  (Farm.valid_iff.mp h).1

theorem Farm.Valid.of_proper (hz : φ.zone.Proper) (hs : Sector.Base φ.rho φ.ok φ.locus) :
    φ.Valid :=
  Farm.valid_iff.mpr ⟨hz, hs⟩

namespace Farm
export Valid (proper of_proper)
end Farm

namespace Dwells

export SiteBridge (stage)
alias mono := SiteBridge.dwells_mono
alias rep := SiteBridge.dwells_rep
alias strong := SiteBridge.dwells_strong

theorem of_reg (h : Header φ r s) (hg : Render.Reg (cut r) s.p s.g) : Dwells φ r s :=
  dwells_iff.mpr ⟨h, hg⟩

theorem reg (h : Dwells φ r s) : Render.Reg (cut r) s.p s.g :=
  (dwells_iff.mp h).2

theorem vac (h : Dwells φ r s) : Render.Vac (cut r) s.g :=
  h.reg.vac

theorem output (h : Dwells φ r s) : Output φ.zone s.p s.g :=
  h.stage.output

end Dwells

namespace Heart

alias rep := SiteBridge.heart_rep
alias strong := SiteBridge.heart_strong

theorem of_access (h : Dwells φ r s) (hr : Qualified φ.zone s.p s.g)
    (ha : QualifiedAccess φ.zone φ.anchor s.p s.g) : Heart φ r s :=
  heart_iff.mpr ⟨h, hr, ha⟩

variable (h : Heart φ r s)
include h

theorem ranked : Qualified φ.zone s.p s.g := (heart_iff.mp h).2.1

theorem access : QualifiedAccess φ.zone φ.anchor s.p s.g := (heart_iff.mp h).2.2

theorem tangent : ∃ e, φ.pinned = true → Tangency φ.zone s.p s.g e := h.ranked.tangent

theorem mono (hl : 0.193 ≤ r') (hr : r' ≤ r) : Heart φ r' s :=
  of_access (h.dwells.mono hl hr) h.ranked h.access

end Heart

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
