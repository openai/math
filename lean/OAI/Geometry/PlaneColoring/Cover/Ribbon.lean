module

public import OAI.Geometry.PlaneColoring.Cover.KnotRules
import OAI.Geometry.PlaneColoring.Cover.Knot.Hairpins
public import OAI.Combinatorics.DegreeTwo.Walk

/-!
# The ribbon condition on knot chains

We use oriented walks (without backtracking) in place of components.
`eq_or_rev` in the generic API handles compatibility of the orientations.

The proof of the ribbon condition is in `Cover.RibbonConstruction`.
-/

public section

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring

abbrev Cover.Chain (H : Cover) := Walk (@Cover.Knot.Adj H)

@[expose] def Cover.Chain.pos {H : Cover} (w : H.Chain) (i : ℤ) : Prop :=
  H.NPos (w i).x (w (i + 1)).x

namespace Cover

class Ribbon (H : Cover) : Prop where
  skip_dists (w : H.Chain) (i : ℤ) :
    0 < dist (w i).x (w (i + 2)).x ∧ dist (w i).x (w (i + 2)).x < 1
  triple_dists (w : H.Chain) (i : ℤ) :
    0 < dist (w i).x (w (i + 3)).x ∧ dist (w i).x (w (i + 3)).x < Real.sqrt 3 ∧
    (w.pos (i + 1) → dist (w i).x (w (i + 3)).x < 1) ∧
    (¬ w.pos (i + 1) → 1 < dist (w i).x (w (i + 3)).x)
  ribbon (w : H.Chain) : w.period = 6 ∨ ∀ i j, w.pos i ↔ w.pos j

/-- The knot adjacency relation gives a graph of degree two. -/
instance knotRegular (H : Cover) [H.ArcRules] : TwoRegular (@Knot.Adj H) where
  ne := Knot.Adj.ne
  symm := Knot.Adj.symm
  exists_neighbors x := by
    refine ⟨x.nbr false, x.nbr true, x.nbr_injective.ne (by decide), fun t => ?_⟩
    rw [Knot.adj_iff]
    constructor
    · rintro ⟨_ | _, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl) <;> exact ⟨_, rfl⟩

end Cover
end OAI.Geometry.PlaneColoring
