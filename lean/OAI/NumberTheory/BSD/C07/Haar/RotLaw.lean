module

public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.BSD.C09.Wave.Phase

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD

/-- Distribution data for local rotations $h_p\in G$ (on primes in $S$). -/
structure RotLaw (G : PhaseGroup) (S : Set Nat.Primes) where
  μ : S → Measure G
  prob (p : S) : IsProbabilityMeasure (μ p)

attribute [instance] RotLaw.prob

namespace RotLaw
variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)

def EqDist : Prop :=
  ∀ (f : Z G → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun n : ℝ => ∑' p : S, primeMass p *
      ∫ h, f (Z.mk (logp p - n) h) ∂(R.μ p)) atTop
        (𝓝 (∫ z, f z ∂(κ G)))

def D (P : Z G → ℝ) (z : Z G) : ℝ :=
  ∑' p : S, primeMass p *
    ∫ h, P (z * (Z.mk (logp p) h)⁻¹) ∂(R.μ p)

end RotLaw

class EqDistBot : Prop where
  «theorem» {S : Set Nat.Primes} (hS : S ∈ cofinite) (R : RotLaw ⊥ S) : R.EqDist

end OAI.NumberTheory.BSD
