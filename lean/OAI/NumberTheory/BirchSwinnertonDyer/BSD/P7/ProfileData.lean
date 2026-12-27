module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Budget


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open P2

namespace Rank

/-- Duration at connecting places: τ for the sink plus an overhead
d times layer height. -/
structure Prices {F : Level} (H f : ℝ) (p q : Profile) (W : Finset (Place F))
    (τ d : ℝ) : Prop where
  nonneg : 0 ≤ τ
  extra : 0 ≤ d
  weight : τ * (∑ w ∈ W, F.mass w) = H*f
  small : (τ+d) * (∑ w ∈ W, F.mass w) ≤ H
  active : ∀ w ∈ W, seamContact F w p q = p.mu * (F.mass w * τ)
  off : ∀ w ∉ W, seamContact F w p q = 0
  pays : ∀ w ∈ W, ∀ h ∈ Set.Ioc (0:ℝ) 1,
    Guard.Budget w (.ofSeam (h • p)) (.ofSeam q) (ENNReal.ofReal (τ+h*d))

variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ}

/-- Simultaneous place data on all positive edges leaving `y`. -/
def Guarded (g : Bip I J Y Z δ) (F : Level) (H : ℝ) (y : I × Y)
    (p : Profile) (q : J × Z → Profile) : Prop :=
  ∃ W : J × Z → Finset (Place F), (Pairwise fun z z' ↦ Disjoint (W z) (W z')) ∧
    ∀ z, 0 < g.f y z → ∃ τ d, Prices H (g.f y z) p (q z) (W z) τ d

end Rank

open Rank

/-- Geometric input to the rank argument for a single graph.
No assumptions on the sinks' thickness shape are needed. -/
structure ProfileData {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ}
    (C : ℝ) (g : Bip I J Y Z δ) where
  F : Level
  H : ℝ
  H_pos : 0 < H

  P : I × Y → Profile
  regular_P (y) : Profile.Regular F (P y)
  apart_P (i) : Pairwise fun y y' => P (i,y) ⊓ P (i,y') = 0
  mu_P (y) : (P y).mu = g.μ y
  mu_P_lt (y) : (P y).mu < 1
  cost_P (y) : ∃ A : ℝ, 0 ≤ A ∧
    (∀ x, P y x ≠ 0 → |x.t| ≤ 1/2 ∧ P y x = A) ∧
    (P y).energy + (2+C*A) * (P y).nu + (C*A) * g.μ y ≤ δ * H * g.μ y

  Q : J × Z → Profile
  regular_Q (z) : Profile.Regular F (Q z)
  apart_Q (j) : Pairwise fun z z' => Q (j,z) ⊓ Q (j,z') = 0
  mu_Q_lt (z) : (Q z).mu < 1
  sum_nu_Q (j) : H ≤ ∑ z, (Q (j,z)).nu
  cost_Q (j) :
    ∑ z, (H * (Q (j,z)).mu + (Q (j,z)).nu + (Q (j,z)).energy) ≤ H * (1 + δ)

  apart_edge (y z) : 0 < g.f y z → P y ⊓ Q z = 0
  mu_edge (y z) : 0 < g.f y z → (P y).mu + (Q z).mu < 1
  guarded (y) : Guarded g F H y (P y) Q

open Filter Plan

/-- Impossibility of simultaneously realizing the two graph geometries
with these numerical guards, for `n` sufficiently large.
Even the levels are allowed to vary over the two graphs and with `n`. -/
def NoGraph : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Plan, ∀ᶠ n : ℕ in atTop,
    ∀ {Y Z Z' : Type} [Fintype Y] [Fintype Z] [Fintype Z'] {s : Source p n Y}
      {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
      {g' : Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)},
      Near s g → Far s g' → ∀ (d : ProfileData C g) (d' : ProfileData C g') (copies : ℕ),
        d'.H = copies * d.H → d.P = d'.P → False

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
