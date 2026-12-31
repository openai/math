module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Corners and fork splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac}

/-- A retract of a wire, with a section. -/
structure Corner (X Y : C) where
  /-- Section. -/
  i : Mor Y X
  /-- Projection. -/
  p : Mor X Y
  ip : i ≫ₐ p = aid Y

attribute [simp] Corner.ip

namespace Corner

variable {X Y : C} (c : Corner X Y)

/-- The internal idempotent. -/
def e : Mor X X := c.p ≫ₐ c.i

/-- Compress to the corner. -/
def read (f : Mor X X) : Mor Y Y := c.i ≫ₐ f ≫ₐ c.p

/-- Restrict as to a subspace. -/
def IsSub (f : Mor X X) : Prop := c.e ≫ₐ f = c.e ≫ₐ f ≫ₐ c.e

/-- Restrict as to a quotient. -/
def IsQuot (f : Mor X X) : Prop := f ≫ₐ c.e = c.e ≫ₐ f ≫ₐ c.e

/-- Extend by a spectator. -/
def pad [SemTensor C] (T : C) : Corner (X ⊗ₒ T) (Y ⊗ₒ T) where
  i := c.i ▷ₐ T
  p := c.p ▷ₐ T
  ip := by rw [← wr_seq, ip, tMap_aid]

end Corner

/-- A two-grade splitting. -/
structure Fork (X : C) where
  K : C
  Q : C
  ker : Corner X K
  quot : Corner X Q
  total : ker.e + quot.e = aid X


variable {X Y : C}

/-- Algebraic (universally split after tensor) witness for a kernel. -/
structure Fork.IsKernel (b : Fork X) (f : Mor X X) : Prop where
  zero : b.ker.e ≫ₐ f = 0
  split : ∃ h, f ≫ₐ h = b.quot.e

/-- A predicate on arrows of the wires. -/
abbrev Allowed (C : Ac) := ⦃X Y : C⦄ → Mor X Y → Prop

/-- Both maps of the corner are allowed. -/
structure Corner.Valid (c : Corner X Y) (a : Allowed C) : Prop where
  i : a c.i
  p : a c.p

/-- Both corners are allowed. -/
structure Fork.Valid (b : Fork X) (a : Allowed C) : Prop where
  ker : b.ker.Valid a
  quot : b.quot.Valid a

/-- Kernels of rational maps can after amplification be given a fork decomposition
with suitably regular arrows both ways. -/
def HasKerSplit [SemTensor C] (live : C → Prop) (rat strict : Allowed C) : Prop :=
  ∀ ⦃X⦄ (f : Mor X X), rat f →
    ∃ (S : C) (b : Fork (X ⊗ₒ S)), live S ∧ b.IsKernel (f ▷ₐ S) ∧ b.Valid strict
