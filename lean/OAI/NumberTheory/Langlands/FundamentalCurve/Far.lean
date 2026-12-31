module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Test

/-!
# Far poses

The group and labels involved in the horizon criterion
(`fc:binary:horizon`). Placement of arithmetical probes is
recorded separately: here only the compact-place point matters,
not the individual evaluation giving that point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup Filter Topology

/-- Prime weight for binary operator tests. -/
def farWeight (p : Nat.Primes) : ℝ :=
  Real.log p.val / p.val

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem farWeight_pos (p : Nat.Primes) : 0 < farWeight p :=
  div_pos (log_prime_pos p) (by exact_mod_cast p.property.pos)

/-- Eligible prime ultrafilter for the intrinsic criterion in
`fc:topos:primetest`. It escapes and discards every set whose
block masses tend to zero along an auxiliary ultrafilter on the
block indices. Equivalently, liftable to a discarding ultrafilter
on (block, prime) pairs. -/
def GoodBeta (β : Ultrafilter Nat.Primes) : Prop :=
  (↑β : Filter Nat.Primes) ≤ cofinite ∧
  ∃ γ : Ultrafilter ℕ, (↑γ : Filter ℕ) ≤ atTop ∧
    ∀ s : Set Nat.Primes, Tendsto (fun n : ℕ =>
      ∑' p : Nat.Primes, ({p | Real.log p.val - n ∈ Set.Icc (0 : ℝ) 1} ∩ s).indicator
        farWeight p) γ (𝓝 0) → sᶜ ∈ β

namespace Ground

/-- Orbit labels. -/
class Places (G : Ground) where
  place : G.Pt → Option Nat.Primes

variable (G : Ground) [G.Places]

/-- Orbit label. -/
abbrev place := Places.place (G := G)

/-- Far place and shift. -/
structure Far where
  prime : Nat.Primes
  pt : G.Pt
  jump : G.Z
  label : G.place pt = some prime
  time : jump.1.toAdd = Real.log prime.val
  fixes : jump • pt = pt

variable {G}

namespace Far

/-- Normalizing duration. -/
def duration (f : G.Far) (a : G.Z) := farWeight f.prime * scale a

theorem duration_pos (f : G.Far) (a) : 0 < f.duration a :=
  mul_pos (farWeight_pos _) (scale_pos _)

end Far

/-- Far order function of a binary operator. -/
def farOrder (γ : Ultrafilter G.Far) {M : Type*} (ν : G.Pt → M → EReal)
    (t : G.Z → G.Z → M) (a : G.Z) : EReal :=
  (γ.map (fun f => ν f.pt (t (a / f.jump) 1) / f.duration a)).lim

private theorem lim_aux {α X : Type*} [TopologicalSpace X] [CompactSpace X]
    (γ : Ultrafilter α) (f : α → X) :
    Tendsto f γ (𝓝 (γ.map f).lim) :=
  (γ.map f).le_nhds_lim

theorem tendsto_farOrder (γ : Ultrafilter G.Far) {M : Type*} (ν : G.Pt → M → EReal)
    (t : G.Z → G.Z → M) (a : G.Z) :
    Tendsto (fun f : G.Far => ν f.pt (t (a / f.jump) 1) / f.duration a)
      γ (𝓝 (farOrder γ ν t a)) :=
  lim_aux γ _

end Ground
end OAI.NumberTheory.Langlands.FundamentalCurve
