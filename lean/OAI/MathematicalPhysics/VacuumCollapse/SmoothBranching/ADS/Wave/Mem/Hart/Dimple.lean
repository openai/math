module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartAPI

/-!
# Testing displacement identities

Reflecting proof (ADS hcell). Read the pin in a solution at odd probe forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack

section
variable [Zoom]

namespace Pairing
variable (p : Pairing)

/-- Odd probe symbol (position and momentum components). -/
def bowed (i : Species) (ψ : K) (l : Fin 4) (u : Orbital) : Orbital :=
  (p.D i ψ)⁻¹ • arr4 (yOp 0 u) (p.R • pOp 0 u)
    ((-K.sin ψ) • yOp 1 u - (2*i.σ*K.cos ψ) • pOp 1 u)
    (K.cos ψ • yOp 1 u - (2*i.σ*K.sin ψ) • pOp 1 u) l

structure Dimple (pr : Bool) (share : Bool → K) : Prop where
  ne (b) : share b ≠ 0
  bound (b) : share b ≲ₖ[haze] 1
  flat {i} : i ∈ active pr → ∀ ψ, p.m i ψ - integralZ circleZ (p.m i) ≺ₖ[haze] 1

def weight (share : Bool → K) (i : Species) :=
  share i.side * integralZ circleZ (p.m i)

def feature (pr : Bool) (share : Bool → K) : Pin :=
  (∑ i ∈ active pr, p.weight share i) • arr4 p.R⁻¹ p.R 1.5 1.5

end Pairing
end

variable [Request] [Design] [Block] [Selection] [Limit] [Theory]

class DimpleLaw : Prop where
  ward {pr p share l} {on : Bool} :
    Allowed Selection.params pr p → p.Dimple pr share →
    let u := Theory.branch pr p
    ∀ {v g}, ActiveWave pr 0 v →
    (∀ i ∈ active pr, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0 ∧
      let h := share (!i.side)
      p.diagonal pr u i ψ (v i ψ) =
        perp (u i ψ)
          (h⁻¹ • (p.pinOp i ψ g (u i ψ) + if on then p.bowed i ψ l (u i ψ) else 0) -
            p.exchange pr u v i ψ)) →
    ∀ k, p.weight share .narrow * g k -
      (if on ∧ k = l then p.feature pr share k else 0) ≺ₖ 1
  tail {p} :
    Allowed Selection.params true p →
    let u := Theory.branch true p
    ∀ {v}, ActiveWave true 0 v →
    (∀ i ∈ active true, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0 ∧ v i ψ = v i 0) →
    ∀ i ∈ active true,
      (kip2 (u i 0) (p.exchange true u v i 0)).re = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
