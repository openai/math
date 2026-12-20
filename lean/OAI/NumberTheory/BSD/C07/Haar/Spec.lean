module

public import OAI.NumberTheory.BSD.C07.Haar.RotLaw
public import OAI.NumberTheory.BSD.C07.Haar.Pin
public import OAI.NumberTheory.BSD.C09.Wave.Profile

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory

open scoped Quaternion

namespace OAI.NumberTheory.BSD
namespace RotLaw
variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)

def excess (l : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in (l : Filter ℝ), w + ε < R.D P (Z.e t * z)}

/-- Numerical kernel rank axioms. -/
structure KernelLaw (k : ℝ → Profile G → ℝ) : Prop where
  nonneg (w : ℝ) (hw : 0 < w) (P : Profile G) : 0 ≤ k w P
  antitone (w : ℝ) (hw : 0 < w) : Antitone (k w)
  supermod (w : ℝ) (hw : 0 < w) (P Q : Profile G) :
    k w P + k w Q ≤ k w (P ⊔ Q) + k w (P ⊓ Q)
  average (w : ℝ) (hw : 0 < w) (P : Profile G)
    (hzero : ∀ g : G, k w (P.tl (Z.mk 0 g)) = 0) :
    w ≤ P.mass

structure Propagation (k : ℝ → Profile G → ℝ) : Prop where
  zero (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop) (w : ℝ) (hw : 0 < w)
    (P : Profile G) (hc : Continuous P)
    (h : ∀ g : G, Z.mk 0 g ∈ R.excess l w P) :
    k w P = 0
  loss (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop) (w : ℝ) (hw : 0 < w)
    (P : Profile G) (hc : Continuous P) (z : Z G) (hz : z ∈ R.excess l w P) :
    ∃ U ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in (l : Filter ℝ),
        ∀ Q : Profile G, (∀ y, y ∉ U → Q (Z.e t * y) = 0) → (∀ y, Q y ≤ h) →
          k w P - k w (P ⊔ Q) ≤ ε * h

def CosetPNT (l : Ultrafilter ℝ) (H : ClosedSubgroup G) : Prop :=
  ∀ P : Profile G, Continuous P →
    (∀ (z : Z G) (h : G), h ∈ H → P (z * Z.mk 0 h) = P z) →
      ∀ g : G, Tendsto (fun t => R.D P (Z.mk t g)) (l : Filter ℝ)
        (𝓝 (∫ x : ℝ, P (Z.mk x g)))

def DenseRotation : Prop :=
  ∀ l : Ultrafilter ℝ, (l : Filter ℝ) ≤ atTop →
    ∀ H : ClosedSubgroup G, R.CosetPNT l H → ∀ g : G, g ∈ H

end RotLaw

namespace C07

class Haar : Prop where
  prepare (s : Set UQuat) :
    ∃ (q : UQuat) (G : PhaseGroup),
      (Finite G ∨ torus ≤ G) ∧
      (∀ x ∈ s, q*x*q⁻¹ ∈ G) ∧
      (∀ H : ClosedSubgroup G, (∀ x ∈ s, ∃ g : G, (g : UQuat) = q*x*q⁻¹ ∧ g ∈ H) →
        ∀ g : G, g ∈ H)
  cosetPNT_of_mem {G : PhaseGroup} {S : Set Nat.Primes} (hS : S ∈ cofinite)
    (R : RotLaw G S) (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop)
    (H : ClosedSubgroup G) (hmem : ∀ p, ∀ᵐ h ∂(R.μ p), h ∈ H) :
    R.CosetPNT l H
  classify {G : PhaseGroup} {S : Set Nat.Primes} (hS : S ∈ cofinite) (R : RotLaw G S)
    (hG : Finite G ∨ torus ≤ G) (hdense : R.DenseRotation)
    (a : Nat.Primes → ℤ)
    (hsecond : ∀ B : ℝ, ∃ Y, B < Y ∧ ∀ t < Y,
      (∑ p ∈ primesOC t Y, primeMass p * ((a p : ℝ)^2 / p.val - 3/2)) ≤ 0)
    (htrace : ∀ p : S, ∀ᵐ g ∂(R.μ p),
      2 * Real.sqrt p.val.val * ((g : G) : ℍ).re = a p)
    (k : ℝ → Profile G → ℝ) (hk : RotLaw.KernelLaw k) (hprop : R.Propagation k) :
    G.Standard ∧ R.EqDist
  shave {G : PhaseGroup} {S : Set Nat.Primes}
    (R : RotLaw G S) (l : Ultrafilter ℝ) (w : ℝ)
    (P : Profile G) (hc : Continuous P) (z : Z G) (hz : z ∈ R.excess l w P) :
    ∃ Q : Profile G, Continuous Q ∧ z ∈ R.excess l w Q ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z', 0 < Q z' → Q z' + δ ≤ P z'
  excess_univ {G : PhaseGroup} {S : Set Nat.Primes}
    (R : RotLaw G S) (hed : R.EqDist) (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop)
    (w : ℝ) (P : Profile G) (hc : Continuous P) (hm : w < P.mass) :
    R.excess l w P = Set.univ
  finite_support {G : PhaseGroup} {S : Set Nat.Primes}
    (R : RotLaw G S) (P : Profile G) (z : Z G) :
    (Function.support fun p : S => primeMass p *
      ∫ h, P (z * (Z.mk (logp p) h)⁻¹) ∂(R.μ p)).Finite

end C07
end OAI.NumberTheory.BSD
