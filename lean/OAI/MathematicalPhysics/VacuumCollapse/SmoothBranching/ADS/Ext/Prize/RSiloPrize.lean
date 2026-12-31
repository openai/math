module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core

/-!
# Accuracy test for both equations

In the compact iteration of ADS the carried accuracy includes
both a vacuum density and an optical target. Compare breact and roptic.
The tests can apply to the effective fields with many packets, none,
or just some, peeled off.

For the optical test we put the result of averaging back into graph
form (a spatial Hamiltonian), and can compare directly to a target
supplied by an optical plate. Tests only need *unit* spatial momenta.
This is helpful for e.g. Euler homogeneity: we don't have to compare
homogeneous extensions all the way to extreme rescalings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

/-- Fields to test. -/
structure Prize (R C : Type) where
  /-- Effective density. -/
  E : (Fin 4 → R) → Matrix (Fin 4) (Fin 4) C
  /-- Effective energy (spatial Hamiltonian). -/
  graph : (Fin 4 → R) × (Fin 3 → R) → R

namespace Prize

/-- Real-scale accuracy test. The argument `goal` supplies the
target of the plate in physical coordinates. -/
def Test (u : Prize ℝ ℂ) (h : Hall ℝ) (μ ε : ℝ) (goal : Plate.Fn ℝ)
    (x : Fin 4 → ℝ) : Prop :=
  (∀ i j, ‖u.E x i j‖ ≤ ε) ∧
  (∀ ξ, ξ ⬝ᵥ ξ = 1 → h.Cone μ x ξ → |goal (x, ξ) - u.graph (x, ξ)| ≤ ε)

variable [Zoom]

/-- Raw fields supply the zoomed ones. -/
structure Link (r : Prize K KC) (u : Hy (Prize ℝ ℂ)) : Prop where
  density : ModelsOn r.E u.E Set.univ
  graph : ModelsOn r.graph u.graph Plate.band

/-- Both tests pass here. -/
def Fits (r : Prize K KC) (h : Hall K) (μ : K) (e : ℝ) (p : Plate K)
    (x : Fin 4 → K) : Prop :=
  (∀ i j, Price e (r.E x i j)) ∧
  (∀ ξ, ξ ⬝ᵥ ξ = 1 → h.Cone μ x ξ → Price e (p.target (x, ξ) - r.graph (x, ξ)))

variable {r s : Prize K KC} {h : Hall K} {μ μ' : K} {e d : ℝ} {p p' : Plate K}
  {x : Fin 4 → K}

theorem Fits.mono (a : r.Fits h μ e p x) (hμ : μ' ≤ μ) (he : d ≤ e) :
    r.Fits h μ' d p x :=
  ⟨fun i j => (a.1 i j).mono he,
   fun ξ u c => (a.2 ξ u ⟨c.1, c.2.trans hμ⟩).mono he⟩

theorem Fits.change_plate (a : r.Fits h μ e p x)
    (hb : ∀ ξ, ξ ⬝ᵥ ξ = 1 → h.Cone μ x ξ →
      Price e (p'.target (x, ξ) - p.target (x, ξ))) :
    r.Fits h μ e p' x :=
  ⟨a.1, fun ξ u c => (hb ξ u c).sub_trans (a.2 ξ u c)⟩

theorem Fits.change_prize (a : r.Fits h μ e p x)
    (he : ∀ i j, Price e (s.E x i j - r.E x i j))
    (hg : ∀ ξ, ξ ⬝ᵥ ξ = 1 → h.Cone μ x ξ →
      Price e (s.graph (x, ξ) - r.graph (x, ξ))) :
    s.Fits h μ e p x :=
  ⟨fun i j => by simpa only [sub_add_cancel] using (he i j).add (a.1 i j),
   fun ξ u c => (a.2 ξ u c).sub_trans (hg ξ u c).sub_symm⟩

end Prize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
