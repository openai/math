module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# A three-way constraint

Used to combine two observation regions and one constraint on their difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {A B C A' B' C' : R.C}

/-- Difference on a pair after tensoring by coefficients. -/
def deltaPair (c : Mor A C) (d : Mor B C) (X : R.C) :
    Mor (bip (A ⊗ₒ X) (B ⊗ₒ X)) (C ⊗ₒ X) :=
  bip.desc (c ▷ₐ X) (-(d ▷ₐ X))

theorem deltaPair_natural (c : Mor A C) (d : Mor B C)
    {X Y : R.C} (f : Mor X Y) :
    bip.map (A ◁ₐ f) (B ◁ₐ f) ≫ₐ deltaPair c d Y =
      deltaPair c d X ≫ₐ (C ◁ₐ f) := by
  apply bip.ext_out <;> simp [deltaPair, tMap_seq_tMap]

theorem deltaPair_via
    {c : Mor A C} {d : Mor B C} {c' : Mor A' C'} {d' : Mor B' C'}
    {s : Mor A A'} {t : Mor B B'} {u : Mor C C'}
    (h : s ≫ₐ c' = c ≫ₐ u) (g : t ≫ₐ d' = d ≫ₐ u) (X : R.C) :
    bip.map (s ▷ₐ X) (t ▷ₐ X) ≫ₐ deltaPair c' d' X =
      deltaPair c d X ≫ₐ (u ▷ₐ X) := by
  apply bip.ext_out <;> simp [deltaPair, tMap_seq_tMap, h, g]

def latch (m : Mor (bip A B) C) (U : Sb A) (V : Sb B) (W : Sb C) :
    Sb (bip A B) :=
  U.prod V ⊓ m.pull W

theorem pull_latch {m : Mor (bip A B) C} {m' : Mor (bip A' B') C'}
    {a : Mor A A'} {b : Mor B B'} {c : Mor C C'}
    (h : bip.map a b ≫ₐ m' = m ≫ₐ c)
    (U : Sb A') (V : Sb B') (W : Sb C') :
    (bip.map a b).pull (latch m' U V W) =
      latch m (a.pull U) (b.pull V) (c.pull W) := by
  rw [latch, Mor.pull_inf, Sb.pull_map_prod, ← Mor.seq_pull, h, Mor.seq_pull, latch]

theorem latch_range {m : Mor (bip A B) C} {m' : Mor (bip A' B') C'}
    {a : Mor A A'} {b : Mor B B'} {c : Mor C C'}
    (h : bip.map a b ≫ₐ m' = m ≫ₐ c) (W : Sb C') :
    latch m' a.range b.range W =
      (bip.map a b).push (m.pull (c.pull W)) := by
  rw [← Mor.seq_pull, ← h, Mor.seq_pull, Mor.push_pull,
    latch, bip.range_map, inf_comm]

def deltaLatch (c : Mor A C) (d : Mor B C) {X : R.C} (S T : Sb X) :=
  latch (deltaPair c d X) ((tLeft A).sub S) ((tLeft B).sub S) ((tLeft C).sub T)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
