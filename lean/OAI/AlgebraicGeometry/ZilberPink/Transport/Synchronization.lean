module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.FilterLimit
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Seed
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Shift

/-! The synchronization interface at one band; use limLink for many. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds

section
variable [M : World] [Arith M] {S : Scale}

structure Fit (S : Scale) (R : ★ Region) : Prop where
  len : Limited ((☆(R.len) : ★ ℕ) / S.ρ)
  small (n : Ix) : Finite n.E → (stereo n R).Small S.ρ

variable [Tangent.Current] [RegisterKit M] {P : Protocol S}

def Seeds (W : P.Lineup) (R : ★ Region) (L : P.Link) : Prop :=
  ∀ {n : Ix} {x : S.PhaseSection n} {y}, Seed W R x y → L.sample.Sync y
end

def Synchronization [Tangent.Current] : Prop :=
  ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
    ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
    ∀ {R : ★ Region}, Fit S R → ∃ L, Seeds W R L

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
