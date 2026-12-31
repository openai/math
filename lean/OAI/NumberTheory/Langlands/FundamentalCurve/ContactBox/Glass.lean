module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Offer
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read

/-!
# A display chart into a BT segment on a given wire
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac
open OrderDual

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

/-- Realization of a window on one wire in a BT segment. -/
structure Glass (p : WinRead S) (d : ℝ) (W : C) where
  seg : Segment d
  see : BoundedLatticeHom (p.pred W)ᵒᵈ seg.W
  mark t : see (toDual (p.mark t W)) = seg.bar t
  gaps x y : gap (see (toDual x)) (see (toDual y)) = gap y x / S.mass W
  splits {X Y : C} (hx : 0 < S.mass X) (hy : 0 < S.mass Y) (i : IsoA (X ⊗ₒ Y) W) :
    ∃ (L R : Segment d) (T : L.Sewn R seg), T.Stitch ∧
      (∀ x, see (toDual (p.map i.hom (p.ten.cyl Y x))) ∈ Set.range T.left) ∧
      (∀ y, see (toDual (p.map i.hom (p.ten.lcyl X y))) ∈ Set.range T.right)

def HasGlass (p : WinRead S) (d : ℝ) :=
  ∀ W : C, 0 < S.mass W → Nonempty (Glass p d W)

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
