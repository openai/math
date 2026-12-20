module

public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.BSD.Good

/-!
# Shortening between unary horizontal widths

At every good point (in particular the generic point), there is
a split mono implementing the shortening in the chosen dyadic
direction. Thus dually it sends all packets as expected.
Used in cone geometry.
-/

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Horiz

class UnaryShortening : Prop where
  exists_arrow (S : ArithSys) (E : Geo) (P : S.A.Point)
      (hP : P.Good (fun p : goodPrimes E => S.place p))
      {v w : ℚ} (hle : v ≤ w) (g : Dyad) :
    ∃ f : P.obj (Z S.coord v) ⟶ₒ P.obj (Z S.coord w),
      (∃ k : P.obj (Z S.coord w) ⟶ₒ P.obj (Z S.coord v),
        k ∘ₒ f = (P.obj (Z S.coord v)).id) ∧
      f.dker = P.dspec _ (pkt S.coord E w g ((w : ℝ) - v)) ∧
      (∀ r, f.dmap (P.dspec _ (pkt S.coord E w g r)) =
        P.dspec _ (pkt S.coord E v g (r - ((w : ℝ) - v)))) ∧
      (∀ g' : Dyad, g' ≠ g → ∀ r, f.dmap (P.dspec _ (pkt S.coord E w g' r)) =
        P.dspec _ (pkt S.coord E v g' r))

end OAI.NumberTheory.BSD.Horiz
