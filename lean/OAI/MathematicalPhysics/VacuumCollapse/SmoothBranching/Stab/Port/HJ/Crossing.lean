module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeDefs

/-!
# Through-tip Hamilton passages

Interface for eikonal and transport construction when the ray meets
the marked one, as used in Hi and Hm (cf. V.I2.1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra Wedge
open Laser.Cross
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Use the full halo even past the crossing on the under sheet (smooth extension).
Use actual sheet on the wedge, i.e. lower and band, but not the tip itself. -/
def redWindow (P : Passage) (S : Hy Sector) (m : Hy ℝ) : Window where
  under := P.Halo
  lower := fun z => sp z ∈ S.lower
  band := fun z => sp z ∈ S.band
  d := fun z => S.ρ (sp (sp z))
  w := fun z => (S.ρ (sp (sp z))) ^ m
  L := fun z => tx 1 (S.r.scale4 (S.ρ (sp (sp z))))
  core := fun _ _ => False

/-- Ordinary extension and agreement with the actual metric in a neighborhood
of the event (agreement below; band estimates separate). -/
structure CrossingData (S : Hy Sector) (τ : ℝ)
    (A : Hy (Bool → Principal)) (A₀ : Bool → Principal) : Prop where
  sector : WValid S
  time : ∀ t : Hy ℝ, t - τ ≺ 1 → Ev (t ∈ S.time)
  matchesNear (i : Bool) : Matches (A i) (A₀ i) (tx τ 0)
  agree : ∀ x : Hy (V 4), ‖x - tx τ 0‖ ≺ 1 → Ev (x ∈ S.lower) → Ev (A true x = A false x)

structure TipPass (S : Hy Sector) (τ : ℝ) (p : V 4) (σ h : ℝ)
    (A₀ : Bool → Principal) (P : Passage) : Prop where
  good : P.Good
  sign : P.σ = σ
  horizon : P.H = 2 * h
  target : P.x h = tx τ 0
  covector : P.p h = p
  under : Trajectory (A₀ false) σ P.x P.p (Set.Icc 0 P.H)
  actual : Trajectory (A₀ true) σ P.x P.p (Set.Icc 0 h)
  launch : ∀ z : Hy (V 5), P.Halo z → z 0 ≺ 1 → Ev (sp z ∈ S.lower)
  terminal : ∀ z : Hy (V 5), P.Halo z → z 0 - P.H ≺ 1 →
    Ev (sp z ∉ closure S.domain)
  band : ∀ z : Hy (V 5), P.Halo z → Ev (sp z ∈ S.band) →
    ‖z - tx h (tx τ 0)‖ ≺ 1

class CrossingAPI : Prop where
  /-- Short through-tip passage. The actual sheet is only needed at C² on
both sides of the wedge; it agrees below the band and has the wedge jet
estimates on the band. Choose an arbitrary closeness threshold for
applicability of the symbol estimates. -/
  crossing {S : Hy Sector} {τ : ℝ} {p : V 4} {σ : ℝ}
      {A : Hy (Bool → Principal)} {A₀ : Bool → Principal}
      (hd : CrossingData S τ A A₀) (hs : σ = 1 ∨ σ = -1)
      (ht : 0 < σ * (A₀ true (tx τ 0) *ᵥ p) 1) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ P : Passage, TipPass S τ p σ h A₀ P ∧
      (∀ s ∈ Set.Icc 0 P.H, dist (P.x s) (tx τ 0) < δ ∧ dist (P.p s) p < δ) ∧
      ∀ m : Hy ℝ, Ev (3 ≤ m) → m ≲ 1 →
        let W := redWindow P S m
        W.Normal ∧ (W.Bounds .base 1 W.w (lift A) → Ready K A P W)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
