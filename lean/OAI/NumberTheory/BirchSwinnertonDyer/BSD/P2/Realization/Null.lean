module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameCompare

/-!
# Null-seam identification of global sections

Over null seams the ordinary frame gives the earlier null system in
window coordinates. Integral, also finite-level via change of coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open Log Rect

variable (R : Realization) [R.World] {I : Type} [Finite I]

abbrev NT (I : Type) := {D : Twist I Pole Seam // D.Null}

/-- Diagram on twists with null seam: the scalar null system itself,
in window coordinates. -/
@[instance_reducible]
def nullDeck (B : AxBlock ℝ I) :
    NT I ⥤ RawOver (R.palette B.s) :=
  @Monotone.functor (NT I) ((NullLayout ℝ Seam R.ref).At B.s) _ _
    (fun D => ⟨_, (B.stitchNull R.ref_nn D.property).onTw⟩)
    (fun _ _ h => Twist.inflate_mono _ _ h) ⋙ R.frameNull.localDiagram _

def nullΓ (B : AxBlock ℝ I) :
    includePred Twist.Null ⋙ P2.Γ (R.frame.mat B) ≅ R.nullDeck B ⋙ reps _ :=
  NatIso.ofComponents
    (fun D => R.frameWide.toEqv.stitch (B.stitchNull R.ref_nn D.property))
    fun {D E} h => R.frameWide.toEqv.stitch_naturality
      (B.stitchNull R.ref_nn D.property) (B.stitchNull R.ref_nn E.property) h.le

def frameWidem (m : ℕ) [NeZero m] :
    ((R.framem m).restrict (wideNull_le_wide R.ref_nn)).Eqv
      ((R.frameNull.baseChange (R.reduceHom m)
        (R.reduceHom_supported m)).restrict (wideNull_le_null R.ref_nn)) :=
  R.frameWide.baseChange (R.reduceHom m) (R.reduceHom_supported m)

def nullΓm (m : ℕ) [NeZero m] (B : AxBlock ℝ I) :
    includePred Twist.Null ⋙ P2.Γ ((R.framem m).mat B) ≅
      R.nullDeck B ⋙ R.reduceOver m B.s ⋙ reps _ :=
  NatIso.ofComponents
    (fun D => (R.frameWidem m).toEqv.stitch (B.stitchNull R.ref_nn D.property))
    fun {D E} h => (R.frameWidem m).toEqv.stitch_naturality
      (B.stitchNull R.ref_nn D.property) (B.stitchNull R.ref_nn E.property) h.le

attribute [local instance 2000] Preorder.smallCategory

/-- Curried deck by seam rows. -/
@[instance_reducible]
def nullGrid (B : AxBlock ℝ I) :
    Rows I ⥤ Net (I → Pole) (RawOver (R.palette B.s)) :=
  grid (R.nullDeck B) (fun s p => ⟨⟨p,s.val⟩,s.property⟩) (fun h k => ⟨k,h⟩)

theorem nullGrid_raw (B : AxBlock ℝ I) :
    R.nullGrid B ⋙ (Functor.whiskeringRight _ _ _).obj (RawOver.forget _) =
      Rect.nullWin R.frameNull B.k := rfl

theorem nullGrid_here (B : AxBlock ℝ I) :
    R.nullGrid B =
      Rect.hereWin .full R.frameNull.toScalarCore B.k ⋙
        (Functor.whiskeringRight _ _ _).obj
          (RawOver.enlarge (R.palette.mono B.range_subset)) := rfl

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
