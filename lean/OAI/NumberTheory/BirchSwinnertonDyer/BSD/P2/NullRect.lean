module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Null
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectangleAccess

/-!
# Compatibility of rectangle and null-seam identifications
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2
open Log

section
namespace ScalarCore.Eqv

variable {A I : Type} {P S R : Type*} [Ring R]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
variable [Controls P] [Controls S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)
variable [Apart P] [Finite I]
variable [ControlsMass P] [ControlsMass S] [ControlsFlip S] [AtlasOf P] [SeamSite S]

variable {W} [W.Framed] {G G' H H' : Layout A P S r}
variable {V : ScalarCore G L M} {V' : ScalarCore G' L M}
variable {f : H ≤ WideLayout A S hr} {g : H ≤ G}
variable {f' : H' ≤ WideLayout A S hr} {g' : H' ≤ G'}
variable (e : (W.restrict f).Eqv (V.restrict g))
variable (e' : (W.restrict f').Eqv (V'.restrict g'))

private theorem stitch_post {D : Twist I P S} {B : AxBlock A I}
    (d : B.Stitch G H D) (d' : B.Stitch G' H' D)
    (k : V.here d.onTw ⟶ V'.here d'.onTw)
    (hc : ∀ h : D.Wide, e.hereApp (d.onHigh _ rfl h) ≫ k =
                           e'.hereApp (d'.onHigh _ rfl h)) :
    (e.stitch d).hom ≫ (reps _).map k = (e'.stitch d').hom := by
  by_cases h : D.Wide
  · rw [e.stitch_high d h, e'.stitch_high d' h]
    simp only [stitchHigh, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
    rw [Category.assoc]
    congr 1
    have := congrArg (reps _).map (hc h)
    rwa [Functor.map_comp] at this
  · exact (e.zeros d h).1.eq_of_src _ _

end ScalarCore.Eqv
end

namespace Realization

attribute [local instance 2000] Preorder.smallCategory
variable (R : Realization) [R.World] {I : Type} [Finite I]

/-- Inclusion of rectangles into null twists. -/
def nullRects : (I → Pole) ⥤ NT I :=
  @Monotone.functor _ _ _ _ (fun p => ⟨Twist.rectangle p, .rectangle p⟩)
    fun _ _ h => ⟨h, le_rfl⟩

/-- The rectangle part of the null system is identified with
the original rectangle diagram, via `R.nullRect`. -/
def nullRectDeck (B : AxBlock ℝ I) : nullRects ⋙ R.nullDeck B ≅ R.rectDeck B :=
  NatIso.ofComponents
    (fun p =>
      let e := asIso (R.nullRect.toEqv.hereApp (R.stitch_rect B p).onTw)
      e)
    fun {p q} h => R.nullRect.toEqv.hereApp_naturality
      (R.stitch_rect B p).onTw (R.stitch_rect B q).onTw
      (Twist.inflate_mono _ _ ⟨h.le, le_rfl⟩)

private theorem app_comp (B : AxBlock ℝ I) (p : I → Pole)
    (h : (Twist.rectangle p : Twist I Pole Seam).Wide) :
    R.frameWide.toEqv.hereApp
        ((B.stitchNull R.ref_nn (.rectangle p)).onHigh _ rfl h) ≫
      (R.nullRectDeck B).hom.app p =
    R.frameBoxFast.toEqv.hereApp ((R.stitch_rect B p).onHigh _ rfl h) := by
  rw [frameBoxFast_eq]
  rfl

/-- After restriction, the two Γ identifications agree. -/
theorem nullΓ_rect (B : AxBlock ℝ I) (p : I → Pole) :
    (R.nullΓ B).hom.app (nullRects.obj p) ≫
      (reps _).map ((R.nullRectDeck B).hom.app p) =
    (R.rectΓ B).hom.app p := by
  have t := R.frameWide.toEqv.stitch_post R.frameBoxFast.toEqv
    (B.stitchNull R.ref_nn (.rectangle p)) (R.stitch_rect B p)
    ((R.nullRectDeck B).hom.app p) (R.app_comp B p)
  exact t

theorem nullΓm_rect (m : ℕ) [NeZero m] (B : AxBlock ℝ I) (p : I → Pole) :
    (R.nullΓm m B).hom.app (nullRects.obj p) ≫
      (reps _).map ((R.reduceOver m B.s).map ((R.nullRectDeck B).hom.app p)) =
    (R.rectΓm m B).hom.app p := by
  apply (R.frameWidem m).toEqv.stitch_post (R.frameBoxFastm m).toEqv
    (B.stitchNull R.ref_nn (.rectangle p)) (R.stitch_rect B p)
    ((R.reduceOver m B.s).map ((R.nullRectDeck B).hom.app p))
  intro h
  have z := congrArg (R.reduceOver m B.s).map (R.app_comp B p h)
  rwa [Functor.map_comp] at z

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
