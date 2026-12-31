module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousIndex

/-!
# Nodes and shafts

Paper 1, mixed:diagram. A node has the prime-index cuts; a shaft gives
nodes and commuting arrows indexed by all widths. Emitter orientation
throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

/-- A node of a scalar diagram, with carrier `X` and prime-index cuts `L`. -/
structure Node (R : Arith) where
  X : R.Bundle
  L : Ix → X.Cut

variable {R : Arith}

/-- Index laws at width `w` and multiplier `r`. -/
structure Node.Valid (n : Node R) (r w : ℝ) : Prop where
  mult_nonneg : 0 ≤ r
  width_nonneg : 0 ≤ w
  neutral : n.X.Neutral
  rank : n.X.rank = r * w
  clear {i} : 0 ≤ i → n.X.Clear (n.L i)
  rank_L {i : Ix} : 0 ≤ i → R.rank (n.L i).obj = r * min w i.degree
  sup {i j : Ix} : 0 ≤ i → 0 ≤ j → n.L (i ⊔ j) = n.L i ⊔ n.L j

/-- Quotient at index `i`, witnessing the target's index structure. -/
structure Node.Link (n n' : Node R) (i : Ix) (f : Mor n.X.obj n'.X.obj) : Prop where
  epic : f.Epic
  ker : (n.X.map n'.X f).ker = n.L i
  push {j} : 0 ≤ j → (n.X.map n'.X f).push (n.L (i + j)) = n'.L j

/-- The carrier, prime flags and radices of an assembled scalar diagram. -/
structure Shaft (R : Arith) where
  node : ℝ → Node R
  rad (w w' : ℝ) (i : Ix) : Mor (node w).X.obj (node w').X.obj

abbrev Shaft.X (s : Shaft R) (w : ℝ) : R.Bundle := (s.node w).X

/-- Shaft laws at multiplier `r`. -/
structure Shaft.Valid (s : Shaft R) (r : ℝ) : Prop where
  node {w} : 0 ≤ w → (s.node w).Valid r w
  link {w w' i} : Hop w w' i → (s.node w).Link (s.node w') i (s.rad w w' i)
  id {w} : 0 ≤ w → s.rad w w 0 = aid _
  comp {w w' w'' i j} : Hop w w' i → Hop w' w'' j →
    s.rad w w' i ≫ₐ s.rad w' w'' j = s.rad w w'' (i + j)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
