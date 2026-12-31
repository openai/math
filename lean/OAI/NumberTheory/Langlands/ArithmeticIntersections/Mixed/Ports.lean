module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away

/-!
# Intermediate payload for the scalar assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

variable [LMS.RevalueAPI.{0}]

/-- At growing top width over one field. Auxiliary system and trial data
can both vary freely with that width. -/
structure Ports (B : Base) where
  hub : ℕ → Hub B.R
  ink : ℕ → Marking B
  aux : ℕ → Marking B

variable {B : Base}

structure Ports.Valid (z : Ports B) (P : Pool B) (T : PlaceTower) (K : GField) : Prop where
  foundation k : (z.hub k).Foundation B.pal (.Iic K) 1 (k+1)
  joint k : (z.ink k).Joint
  le k : z.aux k ≤ z.ink k
  mem k : z.aux k ∈ P
  trials {p : Nat.Primes} {F : GField} {ι : F →+* Cp p} {r : Request F} {w} :
    F ≤ K → r.Fits p w → r.Local ι →
    ∀ a, ∀ t : ℝ, 0 ≤ t → ∀ᶠ S : ℕ in atTop, ∀ᶠ k in atTop,
      Offers (z.ink k) T ι r ((z.hub k).taper p r (.stair S t)) a 0

def Pool.Inundated (P : Pool B) (T : PlaceTower) : Prop :=
  ∀ n, ∃ z : Ports B, z.Valid P T (T.K n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
