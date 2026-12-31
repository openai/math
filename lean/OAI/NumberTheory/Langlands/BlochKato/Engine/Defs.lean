module

public import OAI.NumberTheory.Langlands.BlochKato.Eye
public import OAI.NumberTheory.Langlands.BlochKato.Plan
public import OAI.NumberTheory.Langlands.BlochKato.Grades

/-!
# Energy engines

Data at consumer level of P9 SR/SW. At replica level there are additional matter
(e.g. product-sector laws, catalyst price formulas) and capabilities
(e.g. calibration).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit}

/-- Surface energy engine. The horizontal axis is `false`. Laws required
only on valid acts, slots, good primes (except for remote sites), positive
rays. -/
structure Engine (B : Surface G) where
  /-- Generic geometry. -/
  X : Geo finiteKit
  /-- Free degrees. -/
  free : Grades X
  /-- Remote axis sites. -/
  remote : Remote B X
  /-- Relative observations. -/
  rel : Eye X (TimeGroup G)
  /-- Axis observations (good primes). Full phase space. -/
  axis : Bool → (p : Nat.Primes) → Eye X (Phase G p)
  /-- Exceptional observations (prime, slope). -/
  ray : (p : Nat.Primes) → ℝ → Eye X (PhasePair G p)
  /-- Ordinary local site for each axis orientation and slot. -/
  H : Bool → B.D → Geo finiteKit
  /-- Ordinary local interaction. -/
  J : ∀ i d, Interaction X (H i d)
  /-- Price/characteristic χ of an act. -/
  pay : {A : Lab finiteKit} → Act remote A → ℝ
  /-- Ordinary spectral field, depending on relative script. -/
  w : {A : Lab finiteKit} → Script B.D A → State X A → B.score.Space
  /-- Free exceptional energy field (prime, slope). -/
  dark : {A : Lab finiteKit} → (p : Nat.Primes) → ℝ → State X A → PhasePair G p → ℝ

namespace Engine

variable (E : Engine B)

/-- Characteristic for a plan. -/
def cost (P : Plan E.remote A) : ℝ := P.both.avg fun k => E.pay (P.cell k)

@[simp] theorem cost_plan (m : Act E.remote A) : E.cost m.plan = E.pay m := by
  simp [cost]

end Engine
end OAI.NumberTheory.Langlands.BlochKato
