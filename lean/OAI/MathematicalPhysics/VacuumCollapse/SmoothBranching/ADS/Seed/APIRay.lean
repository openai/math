module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APICassette

/-!
# Preparing both optical sheets

Contract (ADS seed through tube). For each sufficiently short timescale
`U` of the pulse pair, we make a nondegeneracy assertion about the
real pattern. Once a pattern has been fixed with this property we can use
its perturbations to prepare ray charts in the actual scene.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Ultra CEFE
open scoped Topology

variable [Request] [Design] [Scene]

def Litmus (D : Deck) (b : Pattern) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P] [Nonempty P]
    {k : Hy Chamber.KCore} {ρ : ℝ} {spin : Hy (Bool → ℝ)}
    {boost : Hy Chamber.Field} {f : Hy (P → V 4 → Raw)},
    Chamber.KGood D.δ ρ k →
    Chamber.Speeds k.g spin →
    Windup b.U b.rect h peelPower boost →
    Raft D b k boost f →
    ∃ r F, Optics D b f spin r F

class RayAPI : Prop where
  beacon {D : Deck} : D.Good → ∀ᶠ U in 𝓝[>] (0 : ℝ),
    ∀ {b : Hy Pattern},
      Shroud D b → (b.eps ≺ 1) →
      Ev (b.U = U ∧ Wake U b.rect) →
      Motion U b.eps b.rect →
      Ev (Litmus D b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
