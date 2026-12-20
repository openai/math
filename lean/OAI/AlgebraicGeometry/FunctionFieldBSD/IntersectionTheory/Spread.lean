module
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-!
# Finite field models with generating lines
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence

namespace Spread.Unif

private def Desc {X Y : Scheme.{0}} (f : X ⟶ Y) (L : X.Line) : Prop :=
  ∃ J : Y.Line, (f.lineMap J).Isomorphic L

variable {I : Type} [Preorder I] [IsDirectedOrder I]
    {c : I} {S : Tower (WithTop I)} [S.Good]
    {X : ∀ i : Scope c, SFT (S.obj i.idx)}

private lemma descends_generated (U : Unif S X) [CompactSpace (X ⊤).X]
    {L : (X ⊤).X.Line} (h : L.GloballyGenerated) :
    ∀ᶠ i in stages (Scope c), Desc (U.cart (i := i) le_top).hom L := by
  obtain ⟨ι, _, s, hs⟩ := h.exists_generates
  have := isFP_PSpace ι
  filter_upwards [Tower.descends_abs (S := U.tower) hs.hom] with i hi
  obtain ⟨j, ej⟩ := hi
  change (X i).X ⟶ PSpace ι at j
  refine ⟨j.lineMap (PSpace.O1 ι), ?_⟩
  change (U.cart le_top).hom ≫ j = hs.hom at ej
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ej]
  exact hs.hom_lineMap

private lemma pair (U : Unif S X) [CompactSpace (X ⊤).X]
    {L H : (X ⊤).X.Line}
    (gl : L.GloballyGenerated) (gh : H.GloballyGenerated) :
    ∃ (d : I) (Y : SFT (S.obj d)) (r : SFT.Cart (S.map le_top) (X ⊤) Y),
      Desc r.hom L ∧ Desc r.hom H := by
  obtain ⟨d, hd, h⟩ :=
    ((U.descends_generated gl).and (U.descends_generated gh)).from_scope.exists
  let i := (⊥ : Scope d).up hd
  exact ⟨d, X i, U.cart (i := i) (j := ⊤) le_top, h ⊥⟩

private lemma spread_generated [Nonempty I] (Z : SFT (S.obj ⊤)) (fp : IsFP Z.π)
    [CompactSpace Z.X] {L H : Z.X.Line}
    (gl : L.GloballyGenerated) (gh : H.GloballyGenerated) :
    ∃ (d : I) (Y : SFT (S.obj d)) (r : SFT.Cart (S.map le_top) Z Y),
      Desc r.hom L ∧ Desc r.hom H := by
  obtain ⟨c, W, ⟨U⟩⟩ := (spread_obj S Z fp).exists
  have : CompactSpace (W.val ⊤).X := ‹CompactSpace Z.X›
  exact U.pair gl gh

end Spread.Unif

open Spread
namespace PeriodRelations.EffectivePlaces

public theorem FFAlg.model_generated {k : Type} [Field k] [FFAlg k]
    (X : SchFT k) {L H : X.X.Line}
    (gl : L.GloballyGenerated) (gh : H.GloballyGenerated) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E)
      (Y : SchFT E) (u : Sp k ⟶ Sp E) (r : SFT.Cart u X Y)
      (L' H' : Y.X.Line),
      (r.hom.lineMap L').Isomorphic L ∧ (r.hom.lineMap H').Isomorphic H := by
  obtain ⟨F, _, _, _, _⟩ := FFAlg.alg (k := k)
  have fp : IsFP X.π := {}
  have : CompactSpace X.X := QuasiCompact.compactSpace_of_compactSpace X.π
  obtain ⟨d, Y, r, ⟨L', a⟩, H', b⟩ :=
    Unif.spread_generated (S := (RingTower.alg F k).spec) X fp gl gh
  have := RingTower.finite_alg F k d
  exact ⟨IntermediateField.adjoin F (d : Set k), _, Module.finite_of_finite F,
    Y, _, r, L', H', a, b⟩

end PeriodRelations.EffectivePlaces
end OAI.NumberTheory.Transcendence
