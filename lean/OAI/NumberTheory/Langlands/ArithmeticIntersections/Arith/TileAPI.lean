module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id

/-!
# Tiled torsion and lifted letters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

class TileAPI : Prop where
  fresh {R : Arith} {r : R.Radix} {T : R.C} (h : r.Tiled T) :
    (Map.id R).IsFresh T
  exists_tiled {R : Arith} [Rich R] (r : R.Radix) (d : ℝ) (hd : 0 ≤ d) :
    ∃ T : R.C, r.Tiled T ∧ R.deg T = d
  exists_sheet {R : Arith} [Rich R] (r : R.Radix) (t a : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    ∃ T : R.C, (Map.id R).IsFresh T ∧ ∃ s : r.Sheet t T, len R.N s.V = a
  letters {R : Arith} [Rich R] {r : R.Radix} {T : R.C} (h : r.Tiled T)
    {ι : Type} [Finite ι] (x : ι → Mor T T) (k : ℕ) (hk : 0 < k) :
    ∃ B : R.N, len R.N B = 1 ∧ ∃ s : r.Sheet k (T ⊗ₒ R.nObj B),
      ∀ i, Nonempty (Radix.Letter (k := k) s (x i ▷ₐ R.nObj B))

namespace Radix
export TileAPI (exists_tiled exists_sheet)
namespace Tiled
export TileAPI (fresh letters)
end Tiled
end Radix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
