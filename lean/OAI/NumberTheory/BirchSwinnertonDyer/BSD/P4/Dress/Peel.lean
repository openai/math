module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Kanon.PeelImpl

/-!
# Peeling a scalar spectator from a dressed cell

`peel X Y Z`: the isomorphism from the external product for X and Y
to Z, when Y is scalar and X and Y live in disjoint blocks. The
isomorphism is encoded as a `Knot`. It comes by applying integral model
stack in a singleton window.

Here we state its basic laws. For the local formula characterizing the
isomorphism, see the implementation/accessor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress
open Log
variable {C : Context}

/-- Peel off a scalar spectator. -/
noncomputable def peel (X Y Z : Dress C) : Knot X.raw Y.raw Z.raw := by
  exact Kanon.knot X Y Z

namespace Peel
variable {X Y Z : Dress C}

theorem tight (h : Peel X Y Z) : (peel X Y Z).Tight := by
  exact (Kanon.global h).tight

theorem over (h : Peel X Y Z) :
    (peel X Y Z).Over (C.inBlock (X.support ∪ Y.support ∪ Z.support)) := by
  exact (Kanon.global h).over

theorem swap_vec (h : Peel X Y Z) (hx : X.cell.w = 1) (i j) :
    (peel X Y Z).vec (X.raw.dot i) (Y.raw.dot j) =
      (peel Y X Z).vec (Y.raw.dot j) (X.raw.dot i) := by
  exact Kanon.swap h hx i j

theorem regauge (h : Peel X Y Z) {g : Gauge Z.raw} (hg : g.Over (C.inBlock Z.support)) :
    peel X Y (Z.regauge g) = (peel X Y Z).post g.hom g.inv := by
  exact Kanon.regauge h hg

theorem rotates {A B D AB BD ABD : Dress C}
    (hl : Peel A B AB) (hm : Peel B D BD) (hn : Peel AB D ABD) (hp : Peel A BD ABD)
    (d : Disjoint A.support D.support) :
    Knot.Rotates (peel A B AB) (peel B D BD) (peel AB D ABD) (peel A BD ABD) := by
  exact Kanon.assoc hl hm hn hp d

theorem over_of (h : Peel X Y Z) {s : Set ℝ}
    (hx : X.support ⊆ s) (hy : Y.support ⊆ s) (hz : Z.support ⊆ s) :
    (peel X Y Z).Over (C.inBlock s) :=
  h.over.mono (C.inBlock_mono (Set.union_subset (Set.union_subset hx hy) hz))

@[expose] def swapLabel (h : Peel X Y Z) (hx : X.cell.w = 1) (l : (peel X Y Z).Label) :
    (peel Y X Z).Label :=
  l.braid (h.swap hx).tight h.cross h.x.over h.y.over (h.swap_vec hx)

end Peel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress
