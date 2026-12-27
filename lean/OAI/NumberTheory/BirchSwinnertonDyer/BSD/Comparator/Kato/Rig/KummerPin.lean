module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.KummerPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Needle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike.Path

/-!
# Kummer coordinates of the period

For the pinned period x, each t xᵢ lies in the valuation ring of the de Rham
period field. Write cᵢ = θ(t xᵢ). Given s in a complete algebraically closed
ultrametric extension of ℂₚ, `Hike.arrive` constructs a point P with
logarithm a = pᵐs in the frame's Lie unit, for some m, and elements uᵢ
with logarithms cᵢ a.

At level n, choose pⁿ-divisions Y of P and vᵢ of uᵢ as in
`KummerCoordinates`. For each isometric automorphism σ fixing s and ℂₚ,
there are Tate coordinates z for σY − Y such that σ(vᵢ)/vᵢ = ζ(n)^zᵢ,
with exponents taken modulo pⁿ.

Testing this property at the Gauss field relates the normalization to Tsuji's
comparison rule sending a Kummer symbol to d log. This interpretation is
external to the formal proof. See Tsuji, *Semi-stable conjecture of
Fontaine–Jannsen: a survey*, Astérisque 279 (2002).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
open Common BSDSpec.Kato
open Nat (Primes)
open Cubic
open scoped Classical

variable {W : WeierstrassCurve ℤ} [(W.baseChange ℚ).IsElliptic] {p : Primes}

theorem Rig.kummerPin (R : Rig (ec (W.baseChange ℚ)) W p)
    (speed : R.model.speed = adjust (W.baseChange ℚ))
    (torsion : ∀ v n, R.model.torsion v n =
      (π _).symm ((ec (W.baseChange ℚ)).tateCofEquiv p v n))
    (d) : KummerPin R.F d := by
  exact Hike.arrive R speed torsion d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
