module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADM
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Expansion

/-!
# Reading ADM four-momentum from a metric expansion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter

set_option autoImplicit false
@[expose] public section

noncomputable section
open SmoothBranching

open Kerr Pulse.ADM Set Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

/-- Physical metric in compactified advanced coordinates;
`L` sets length units. -/
def physical (L : ℝ) (h : Lor (flat 4)) : Lor (flat 4) :=
  ⟨fun z => (h.cone z).scale ((L / x z)^2)⟩

/-- Use isotropic Schwarzschild coordinates to first order,
for a reference mass `m`. -/
def bend (m r : ℝ) := r + 2 * m * Real.log r

def emb (m L : ℝ) (y : V 3) : V 4 :=
  polar (bend m (rad y / L)) (rad y / L + m)⁻¹ (dir y)

def radius (m : ℝ) (z : V 4) : ℝ := (x z)⁻¹ - m

def rise (m : ℝ) (z : V 4) : ℝ := z 0 - bend m (radius m z)

def space (m L : ℝ) (z : V 4) : V 3 := (L * radius m z) • ang z

/-- Coordinates used near the asymptotic end. -/
structure ChartFacts (m L : ℝ) : Prop where
  limit : Tendsto (x ∘ emb m L) (cocompact _) (𝓝[>] 0)
  product : Tendsto (fun y => emb m L y 0 * x (emb m L y)) (cocompact _) (𝓝 1)
  left : ∀ᶠ y in cocompact _,
    ContDiffAt ℝ ∞ (emb m L) y ∧
    rise m (emb m L y) = 0 ∧ space m L (emb m L y) = y
  right : ∀ᶠ z in comap x (𝓝[>] 0),
    ContDiffAt ℝ ∞ (rise m) z ∧ ContDiffAt ℝ ∞ (space m L) z ∧
    (rise m z = 0 → emb m L (space m L z) = z)
  proper : Tendsto (space m L) (comap x (𝓝[>] 0)) (cocompact _)

/-- Asymptotic slice tail gives ADM readings. -/
structure Reads (m L : ℝ) (g : Lor (flat 4)) (p : V 4) (zeroTT : Prop) : Prop where
  spacelike : ∀ᶠ y in cocompact _, ((g.data (emb m L)).h y).PosDef
  temporal : ∀ᶠ y in cocompact _,
    ∀ v, g.causal (emb m L y) v → v ≠ 0 → 0 < fderiv ℝ (rise m) (emb m L y) v
  data (d : Data) (h : d =ᶠ[cocompact _] g.data (emb m L)) :
    Asymp d ∧ d.HasADM p ∧ (zeroTT → d.Fine (p 0))

def Compatible (E : Expansion) (V : Voltmeter) : Prop :=
  ∀ c : Charge, c.Smooth → ∃ m : ℝ,
    ∀ (L : ℝ), 0 < L → ∀ (h : Lor (flat 4)), (∀ k, E.Fits k c h.mat) →
      let g := physical L h
      (∀ᶠ y in cocompact _,
        let z := emb m L y
        g.causal z (tx 0 (-ang z)) ∧ ∃ U, z ∈ U ∧ g.Regular 1 U) →
      Reads m L g (L • V.read c) (∃ m', c.Sch m')

class API : Prop where
  coords (m : ℝ) {L : ℝ} : 0 < L → ChartFacts m L
  voltage (E : Expansion) : ∃ V, Compatible E V

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter
