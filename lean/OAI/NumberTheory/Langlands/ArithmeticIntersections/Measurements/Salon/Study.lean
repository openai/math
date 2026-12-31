module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core
public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Multisite packets: the vertical comparison criterion

Here `H` indexes scalar inputs and `T` indexes varying scores/intercepts.
They are finite. Quote requisite price via a function `pay : Pay p H T`.
Thus `pay u t` uses exact algebraic inputs; it can take either infinity.

For comparison on the projective line work in any affine chart containing
the test domain (available for each test separately). Comparison here is
the classical-points formulation as in `BLine.BoundPSH`, simply for
extended-real functions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

open BLine Topology

abbrev Land (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)

variable {H T : Type}

structure Prices (U : Set (BLine (Land p))) (pay : Pay p H T)
    (g : Land p → H → Land p) (t : Land p → T → ℝ) (P : Land p → EReal) : Prop where
  exact_quote (z) : pt z ∈ U → ∃ δ : ℝ, 0 < δ ∧
    ∀ u, (∀ x, dist (algebraMap _ _ (u x)) ((g z x).val 0) ≤ δ) → pay u (t z) = P z
  locally_constant (z) : pt z ∈ U → ∀ᶠ w in 𝓝 z, P w = P z
  compare : (∀ x ∈ U, ∃ B : ℝ, ∀ᶠ z in x.cn, P z ≤ B) →
    ∀ (b : Box (Land p)), b.set ⊆ U → ∀ h, HarmOn b.set h →
      (∀ x ∈ b.bd, ∀ᶠ z in x.cn, P z ≤ h z) → ∀ z, pt z ∈ b.set → P z ≤ h z

def Vertical (pay : Pay p H T) : Prop :=
  ∀ {S : Study (Land p)}, S.Admissible →
    ∀ {U}, IsOpen U → U ⊆ S.region →
      ∀ g : Land p → H → Land p, (∀ x, S.RegOn U (fun z => g z x)) →
        ∀ t : Land p → T → ℝ, (∀ i, HarmOn U (fun z => t z i)) →
          ∃ P, Prices U pay g t P

class Conference : Prop where
  vertical {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s} {H T : Type}
    [Finite H] [Finite T] {pay : Pay p H T} :
    Stable pay → Teachable f pay → Vertical pay

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
