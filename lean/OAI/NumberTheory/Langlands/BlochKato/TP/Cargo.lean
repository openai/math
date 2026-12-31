module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.Negative
public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing

/-!
# Coefficient packages

Raw-cargo interface to TP. Later hypotheses will tie these to the rest
of the setup: marker deployment on both carriers, the local restriction
with respect to a specific place (via base), and arithmetic checks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable (K : Type) [Group K] [TopologicalSpace K]
  (p : ℕ) [Fact p.Prime]
  (D I d : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

structure Cargo where
  /-- Base rotor, weight 1/2. -/
  R : Rotor K p (D × I)
  /-- Deep twist. -/
  n : ℕ
  /-- Unified finite set of bad primes for coefficient matching. -/
  bad : Finset Nat.Primes
  /-- Level for the compact representation. -/
  q : LieQuotient K
  /-- Marker heights. -/
  χ : Chime K d
  /-- Marker blocks and multiplicities. -/
  C : Choir K d (D × I)
  kit : BKF.Kit p (D × I)
  wing : kit.Wing

structure Toy where
  kit : BKF.Kit p Unit
  wing : kit.Wing

variable {K p D I d}

namespace Cargo

abbrev effective (c : Cargo K p D I d) := c.R.twist c.n

universe u

-- The same ambient parameter hypotheses as in the wind condition,
-- to keep APIs stable (even though not needed at every step).
structure Good [GalCompact K] [Stabilizers K] [Fintype d] (c : Cargo K p D I d) : Prop where
  sound : c.R.Sound
  rate : c.R.rate = 1 / 2
  awake : c.R.Awake
  lesser : c.R.Lesser c.q
  pBad : ⟨p, Fact.out⟩ ∈ c.bad
  unram : ∀ q ∉ c.bad, c.R.Unram (Wind.place q)
  chime : c.χ.Sound
  chime_lesser : c.χ.Lesser c.q
  spare : c.χ.Spare
  choir : c.C.Sound c.χ c.R.U
  wing : c.wing.Sound.{u}
  pos : 0 < c.kit.n
  deep : 2 * c.kit.w < c.n

/-- The direct method can be tried: we have suitable wind
on the cargo itself (as opposed to working via another rotor). -/
def HasWind [GalCompact K] [Stabilizers K] (c : Cargo K p D I d) : Prop :=
  ∃ W : Wind I, W.Blow c.effective c.q c.bad

end Cargo

universe u

structure Toy.Good (t : Toy p) : Prop where
  tate : t.kit.Tate
  wing : t.wing.Sound.{u}

end OAI.NumberTheory.Langlands.BlochKato.TP
