module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor

/-!
# Footprint at a good prime

Pulling readings (of horizontal/vertical/relative depths or lengths)
to a ray at phase pair z and slope s.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G) {p : Nat.Primes}

/-- Relative factor at ray s. -/
def rayFactor (s : ℝ) (y : TimeGroup G) : ℝ :=
  min 1 (s * Age.u y)

/-- Pull readings to a ray. Intended for f meeting only finitely many legs. -/
def rayPull (z : PhasePair G p) (s : ℝ)
    (h v : Phase G p → ℝ) (f : TimeGroup G → ℝ) : ℝ :=
  h z.1 + s * v z.2 +
    ∑ᶠ n, rayFactor s (phaseLeg (B.phi p) n z) * f (phaseLeg (B.phi p) n z)

/-- Scalar footprint (order of contact). Intended for compact pitch support. -/
def foot (z : PhasePair G p) (s : ℝ) (d : B.D) : ℝ :=
  B.rayPull z s (B.depth p (B.side false d)) (B.depth p (B.side true d)) (B.age d)

end OAI.NumberTheory.Langlands.BlochKato.Surface
