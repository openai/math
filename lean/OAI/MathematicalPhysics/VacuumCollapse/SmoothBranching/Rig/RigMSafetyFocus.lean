module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreTests

/-!
# Clearance for focus flashes through the red event

See Ap1, using continuation only through the cap here. Cf. similar clearance
for rank probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Cal Cyl Geometry

/-- Directions available through a point on red, with uniform margins
under motion of sites, red seed and station. `Z` is the original finite
set of sites in physical coordinates (echoes accounted for automatically). -/
class FocusClearAPI [SiteCore] : Prop where
  patch {φ : Farm} {r : ℝ} {s : Shell} {S : Safety}
      (hs : Header φ r s) (hv : S.Valid φ s)
      {Z : Set (V 4)} (hf : Z.Finite) (hz : Z ⊆ Sector.tube φ.rho) (t : ℝ)
      {ι : Type} {l : Filter ι} {s' : ι → Shell} (hl : StrongShell φ l s' s) :
    ∃ U : Set (V 3), IsOpen U ∧ (∃ p ∈ U, rad p = 1) ∧
      ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ᶠ i in l, ∀ B ≥ B₀, ∀ d : Kit,
        d.g = (s' i).g → d.period = s.p → d.mid ∈ Icc (cut 0.182) (cut r) →
        (∀ j ∈ d.slots, ∃ z ∈ Z, dist (d.v j).x z ≤ B₀⁻¹) →
        ∀ u, |u - t| ≤ B₀⁻¹ → d.red.x = ofI (tx u ((s' i).red u).1) →
          ∀ c : Flash, dir (sp (d.red.k (dir c.ξ))) ∈ U → d.FocusGood φ.θ.S B c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
