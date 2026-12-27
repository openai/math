module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

/-!
# Covariance criterion for algebraization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open BSD.Common BSD.Modular
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

variable {D : ℕ} [NeZero D]

/-- Criterion on a family of functions valued in a projective variety.

Continuous on the upper half-plane. In some affine chart the family
is given meromorphically by a tuple of weight zero, i.e., for each
coordinate function, a modular function for each marking, satisfying
the modular slash law, meromorphicity at cusps, and Galois compatibility
of q-expansions. -/
structure Covariant (E : Sch ℚ) (r : ℚ →+* ℂ) (f : Label D → ℂ → E.pt r) : Prop where
  cont (M) {z : ℂ} : 0 < z.im → ContinuousAt (f M) z
  mer : ∃ c : E.AffChart, ∀ b : c.S, ∃ g : Label D → GF.Mer,
    GF.Weight D 0 (fun A => g (Auto.GL2.gl A)) ∧
    ∀ M (z : ℂ), 0 < z.im → ∀ᶠ w in 𝓝[≠] z, c.contains (f M w) ∧
      c.coord b (f M w) = g M (UpperHalfPlane.ofComplex w)

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
