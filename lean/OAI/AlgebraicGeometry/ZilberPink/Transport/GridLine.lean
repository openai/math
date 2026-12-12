module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridData
public import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepChoice
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet

/-! A grid line for transport purposes occurs in each thermal
engine and is internal across engines. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid Nonstandard OAI.NumberTheory.Transcendence Groups PeriodBounds StateSpace

variable [M : World] [Arith M]

abbrev Line (t : Temp) (a : ★ Arena) := ★(ℤ → ComplexState a t Unit)

variable [ExactWireKit M] {S : Scale} (P : Protocol S)

abbrev Lineup := ∀ s : GridParameters S, Line P.t s.arena

variable {P}

abbrev pitch (i : ★ ℤ) : ★ ℕ := ☆(i.natAbs)

def markerError (n : FI) {t : Therm} {a : Arena} (W : ℤ → ComplexState a t Unit)
    (R : Region) :=
  dist ((cfamily fun _ : n.α => W 0).restrict (R.all _))
    (HodgeBounds.podium a t (n.α × Bool) R 0)

abbrev edgeH {t : Therm} {a : Arena} (W : ℤ → ComplexState a t Unit) (i : ℤ) :=
  Vec.gauge.H (W i) (W (i+1))

structure Timed (W : P.Lineup) : Prop where
  common : ∃ f : ★(∀ s : ThermalData ⬡(S.k), ℤ → ComplexState s.engine.arena ⬡(P.t) Unit),
    ∀ s : GridParameters S, ☆(⬡(W s) = f s)
  localized (s) : ☆(((⬡(W s)) 0).Localized)
  maxwell (s) (i : ★ ℤ) : Standard (pitch i) → ☆(((⬡(W s)) i).Maxwell)
  edge (s) (i : ★ ℤ) : Standard (pitch i) →
    Tiny (S.k * ☆(edgeH ⬡(W s) i) / S.ρ)
  speed (s) (n : Ix) (p : ★(n.α → ℤ)) (d : ★ ℕ) :
    Standard n.card → Standard d → ☆(∀ i, (p i).natAbs ≤ d) →
    ☆(OrbitBound (cfamily fun i => (⬡(W s)) (p i)) ⬡(sExp ((S.C - 1) * S.k)))
  marker (s) (n : Ix) (R : ★ Region) :
    Standard n.card → Tiny (☆(markerError n ⬡(W s) R) / sSqrt S.ρ)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
