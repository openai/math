module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject

/-!
# Green identities and quartic formula

See ADS quartic. We need Green identities for solutions with Dirichlet
source at the timelike boundary. Only the cubic normal jet of the metric
is needed in `Gentle`, see `Field`. We also use symmetry of the trilinear
functional for two normalizable legs (`greenM`).

The bulk quartic formula computes the L²-normalized chiral quartic
`actualB`. For this application legs may be specified just by their
corner in a flat wall patch; the criterion uses the constant 2i/3 and
**negative-conjugate** out legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open RSec MeasureTheory
open scoped Matrix

class GreenTheory : Prop where
  gentle_add {h k} : Gentle h → Gentle k → Gentle (h+k)
  gentle_sub {h k} : Gentle h → Gentle k → Gentle (h-k)
  normal_gentle {h} : Normal h → Gentle h

  corner_deck {h} : Gentle h → PEven h →
    ∀ p, corner h (Dia.wallWind p) = corner h p
  corner_odd {h} : Gentle h → POdd h →
    ∀ p, corner h (Dia.wallWind p) = -corner h p
  wall_deck {h} : Gentle h → PEven h →
    ∀ p, wall h (Dia.wallWind p) = wall h p
  corner_cont {h} : Gentle h → Continuous (corner h)
  corner_symm {h} : Gentle h → ∀ p, (corner h p).IsSymm
  corner_tf {h} : Gentle h → ∀ p, (edge p * corner h p).trace = 0
  corner_add {h k} : Gentle h → Gentle k → corner (h+k) = corner h + corner k
  corner_sub {h k} : Gentle h → Gentle k → corner (h-k) = corner h - corner k

  integrable_charge {h k} : Gentle h → Gentle k →
    Integrable (charge (corner h) (wall k)) Dia.wallVol

  integrableMv {h k g} : Gentle h → Normal k → Normal g →
    IntegrableOn (vote h (M k g)) Dia.slab

  integrableMv' {h k g} : Gentle h → Normal k → Normal g →
    IntegrableOn (vote k (M h g)) Dia.slab

  green {h k} : Gentle h → Gentle k → Free h → Free k →
    (∫ p, charge (corner h) (wall k) p ∂Dia.wallVol) =
      ∫ p, charge (corner k) (wall h) p ∂Dia.wallVol

  greenPair {h k f g} : Gentle h → Gentle k → Free h → corner k = 0 →
    Normal f → Normal g → PairEq f g k →
    IntegrableOn (vote h (L k)) Dia.slab ∧
    (∫ x in Dia.slab, vote h (L k) x) =
      -3 * ∫ p, charge (corner h) (wall k) p ∂Dia.wallVol

  greenM {h k g} : Gentle h → Normal k → Normal g →
    (∫ x in Dia.slab, vote h (M k g) x) = ∫ x in Dia.slab, vote k (M h g) x

/-- Predicted corner in wall patch with flat polarization normalized
to 2i/3. Only used where the conformal factor is positive. -/
def inCorner (a : GravOsc) (p : cyl) : CM 3 :=
  let J := (Dia.wallLor p).map Complex.ofReal
  (2 * Complex.I / 3 * ((Dia.wallScale p : ℂ) ^ 3)⁻¹) •
    (Jᵀ * Tree.wallPol a (Dia.wallMap p) * J)

structure Matches (a : GravOsc) (h : TDisk) : Prop extends OpenLeg h where
  match_corner (p) (hp : 0 < Dia.wallScale p) : corner h p = inCorner a p

structure OutMatch (a : GravOsc) (h : TDisk) : Prop extends OpenLeg h where
  match_corner (p) (hp : 0 < Dia.wallScale p) : corner h p = -(inCorner a p).map star

class BulkTheory [SecNorm] : Prop where
  quartic : Tree.IsQuartic actualB

  bulk : ∃ c : ℂ, ∀ ⦃a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄⦄,
    Rapid a₁ → Rapid a₂ → Rapid a₃ → Rapid a₄ →
    Matches a₁ h₁ → Matches a₂ h₂ → OutMatch a₃ h₃ → OutMatch a₄ h₄ →
    ∃ p₁₂ p₁₃ p₂₃, PairLeg h₁ h₂ p₁₂ ∧ PairLeg h₁ h₃ p₁₃ ∧ PairLeg h₂ h₃ p₂₃ ∧
      IntegrableOn (vote h₄ (obstruction h₁ h₂ h₃ p₁₂ p₁₃ p₂₃)) Dia.slab ∧
      actualB a₁ a₂ a₃ a₄ = c * tally h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
