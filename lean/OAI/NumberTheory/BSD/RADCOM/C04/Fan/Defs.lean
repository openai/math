module
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {L : Type*} [Lattice L]

/-- Complementarity on an interval. -/
structure IsComplOn (lo hi x y : L) : Prop where
  inf : x ⊓ y = lo
  sup : x ⊔ y = hi

/-- The cut `u` splits across `x` and `y`. -/
structure SplitsAt (x y u : L) : Prop where
  lower : x ⊓ y ≤ u
  upper : u ≤ x ⊔ y
  sup : (u ⊓ x) ⊔ (u ⊓ y) = u

variable {Λ Λ' ι : Type*}

/-- A finite packet test. The convention is that each site has its own depth. -/
def packetMeet (hi : L) (P : Λ → ℝ → L) (s : Finset Λ) (d : Λ → ℝ) : L :=
  fmeet hi s (fun g => P g (d g))

/-- Two packet tests, on disjoint labels, with combined depth exactly the span. -/
def FanPair (hi : L) (a : ℝ) (P : Λ → ℝ → L) (x y : L) : Prop :=
  ∃ s t : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s t ∧
    (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ e i) ∧
    (∑ i ∈ s, d i) + (∑ i ∈ t, e i) = a ∧
    packetMeet hi P s d = x ∧ packetMeet hi P t e = y

/-- A packet fan in an interval, with span `a`. -/
structure IsFan (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  pos : 0 < a
  mem (g t) : P g t ∈ Set.Icc lo hi
  anti (g) : Antitone (P g)
  zero (g) : P g 0 = hi
  full (g) : P g a = lo
  compl {x y} : FanPair hi a P x y → IsComplOn lo hi x y

/-- Stable under packet partitions. -/
structure FanStable (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  splits {x y} : FanPair hi a P x y → SplitsAt x y u

/-- Two packet fans whose packets respect the other's partitions. -/
structure CompatibleFans (lo hi : L) (a b : ℝ)
    (P : Λ → ℝ → L) (Q : Λ' → ℝ → L) : Prop where
  left : IsFan lo hi a P
  right : IsFan lo hi b Q
  stable_left (g t) : FanStable lo hi b Q (P g t)
  stable_right (g t) : FanStable lo hi a P (Q g t)

/-- A family of pairwise compatible fans. -/
structure IsFanFam (lo hi : L) (s : Set ι)
    (a : ι → ℝ) (P : ι → Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  fan {i} : i ∈ s → IsFan lo hi (a i) (P i)
  stable {i j} : i ∈ s → j ∈ s → i ≠ j →
    ∀ g t, FanStable lo hi (a i) (P i) (P j g t)

/-- Stability under each fan in a family. -/
structure FamStable (lo hi : L) (s : Set ι)
    (a : ι → ℝ) (P : ι → Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  stable {i} : i ∈ s → FanStable lo hi (a i) (P i) u

/-- A rectangle in a family. -/
def packetRect (lo : L) (P : ι → Λ → ℝ → L) (s : Finset ι) (g : ι → Λ) (d : ι → ℝ) : L :=
  fjoin lo s (fun i => P i (g i) (d i))

end OAI.NumberTheory.BSD.RADCOM
