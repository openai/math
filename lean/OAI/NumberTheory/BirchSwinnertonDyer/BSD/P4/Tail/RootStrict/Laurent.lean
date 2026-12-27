module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.Constants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandDup

/-!
# Laurent systems from bands

Tests on individual bands (with guarded subdivision) imply the
tests for the corresponding Laurent system. With geometric delays,
duplication of the inner pro level of its formal cohomology gives
an isomorphism in the indicated range.

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandDup` for proofs.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.RootStrict

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Stars BSD.P4.Wide

universe v u

variable {ι G : Type} [LinearOrder ι] [Group G]
  {p : Aster ι G → Prop} {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
  {C : Type u} [Category.{v} C] [Abelian C]
  {X : Subtype p ⥤ Band C} {s : RootStrict X}

theorem Basic.subdivision (h : s.Basic) :
    Subdivision (X ⋙ Band.laurFunctor C) := by
  exact h.subdivision_impl

theorem Basic.acyclicShrink (h : s.Basic) :
    AcyclicShrink (X ⋙ Band.laurFunctor C) := by
  exact h.shrink_impl

theorem Insert.acyclicInsert (h : s.Insert ℓ bw) :
    AcyclicInsert (X ⋙ Band.laurFunctor C) ℓ bw := by
  exact h.insert_impl

theorem tests12 (h : s.Basic) (k : s.Insert ℓ bw) :
    Tests12 (X ⋙ Band.laurFunctor C) ℓ bw :=
  ⟨h.subdivision, h.acyclicShrink, k.acyclicInsert⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Duplication of the inner pro level gives an isomorphism on
Laurent formal cohomology (singleton in 1+d). -/
theorem isIso_dup (h : s.Basic) (k : s.Insert ℓ bw) (speed : BandSpeed X)
    (stage : Stage b ℓ p) (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    (A : FaceLimit ((X ⋙ Band.laurFunctor C) ⋙ Pro.const))
    (d i : ℤ) (size : i - d + 2 ≤ J.card) :
    IsIso ((Pro.mapNatTrans (Ind.mapNatTrans Pro.dup)).app
      (((faceCochain d J).obj A.diagram).homology i)) := by
  exact isIso_dup_impl h k speed stage J axes A d i size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.RootStrict
