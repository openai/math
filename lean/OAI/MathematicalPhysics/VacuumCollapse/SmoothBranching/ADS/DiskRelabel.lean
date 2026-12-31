module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges

/-!
# Relabeling the disk

As an alternative to using fixed initial parametrization one may
want to take a quotient (ADf3). We give here the action and
openness for saturation of data sets. E.g., to project the
agreements and convergences to that quotient, or to have also the
comparison representatives from `Reflect.Hour` in the saturation.

The topology argument is as for jet ball openness in
`Boundary.InitialProof`, where the proofs for relabeling are also
included.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

/-- Smooth diffeomorphism of the closed spatial ball, fixing edge points. -/
structure DiskRelabel (φ : V 3 → V 3) : Prop where
  cd : CdNear (flat 3) (flat 3) ∞ φ disk
  det : ∀ x ∈ disk, (jac (flat 3) (flat 3) φ x).det ≠ 0
  bij : BijOn φ disk disk
  edge : ∀ θ : sph 2, φ θ.1 = θ.1

namespace DiskRelabel

/-- Right action by pullback, used on admissible data. -/
def act (φ : V 3 → V 3) (d : IData) : IData where
  h := (interior disk).indicator ((flat 3).pullback (flat 3) φ d.h)
  k := (interior disk).indicator ((flat 3).pullback (flat 3) φ d.k)

def saturate (O : Set IData) : Set IData :=
  {d | ∃ φ, DiskRelabel φ ∧ d ∈ act φ '' O}

class API : Prop where
  refl : DiskRelabel id
  comp {φ ψ} : DiskRelabel φ → DiskRelabel ψ → DiskRelabel (φ ∘ ψ)
  inverse {φ} : DiskRelabel φ → ∃ ψ, DiskRelabel ψ ∧ InvOn ψ φ disk disk
  inside {φ} : DiskRelabel φ → BijOn φ (interior disk) (interior disk)

  admissible {φ} {d : IData} :
    DiskRelabel φ → d.Admissible → (act φ d).Admissible
  charges {φ} {d : IData} :
    DiskRelabel φ → d.Admissible → (act φ d).charges = d.charges
  act_self {φ} {d : IData} :
    DiskRelabel φ → d.Admissible → EqOn φ id disk → act φ d = d
  act_comp {φ ψ} {d : IData} :
    DiskRelabel φ → DiskRelabel ψ → d.Admissible → act (φ ∘ ψ) d = act ψ (act φ d)

  dev {M : Mfd 4} {W : Wall M} {U σ φ} :
    DiskRelabel φ → W.Dev U σ → W.Dev U (σ ∘ φ)
  data {M : Mfd 4} {W : Wall M} {U σ φ} :
    DiskRelabel φ → W.Local ∞ U → W.Slice U σ → W.data (σ ∘ φ) = act φ (W.data σ)
  mg {M : Mfd 4} {W : Wall M} {U σ φ} :
    DiskRelabel φ → W.MG U σ → W.MG U (σ ∘ φ)

  image {φ O} : DiskRelabel φ → IData.Open O → IData.Open (act φ '' O)
  open_saturate {O} : IData.Open O → IData.Open (saturate O)

end DiskRelabel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
