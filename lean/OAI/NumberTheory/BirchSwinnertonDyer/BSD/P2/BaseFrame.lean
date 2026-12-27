module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps

/-!
# Change of coefficients for scalar frames

Base change (staying within a coefficient universe) carries frames.
Also, frames transfer along scalar
equivalence. The compatibility at wide-diagram level suffices here;
we do not need atlas comparisons of matrix sheaves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P2
open Log
universe v

section
variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S]
variable [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {C D : Type*} [Category.{v} C] [Preadditive C] [Category.{v} D] [Preadditive D]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {X Y : WideTwist P S hi ⥤ C}

private theorem post_frame (h : IsProjectiveFrame lo hi G X) (F : C ⥤ D) [F.Additive] :
    IsProjectiveFrame lo hi G (X ⋙ F) := by
  exact h.map_same F

private theorem iso_frame (h : IsProjectiveFrame lo hi G X) (e : X ≅ Y) :
    IsProjectiveFrame lo hi G Y := by
  obtain ⟨R,h,⟨q⟩⟩ := h
  exact ⟨R, h, ⟨q ≪≫ Functor.isoWhiskerRight e _⟩⟩

end

namespace ScalarCore

variable {A I : Type} {P S : Type*} {R : Type v} [Ring R]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
variable [Controls P] [Controls S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)
variable {V : ScalarCore (WideLayout A S hr) L M}
variable {R' : Type v} [Ring R'] {L' : Plot R'} {M' : Support A R'}
variable (F : PlotHom L L') (h : F.Supported M M')
variable [Finite I] {ι : Type}

theorem baseChange_wide (B : AxBlock A I) :
    (W.baseChange F h).wide B = W.wide B ⋙ RawOver.baseChange _ (h B.s) := rfl

variable {W} in
def Eqv.wideIso (e : Eqv W V) (B : AxBlock A I) :
    W.wide B ≅ V.wide B :=
  Functor.isoWhiskerLeft _ (e.localDiagramIso B.s)

variable [ControlsMass P] [ControlsMass S] [ControlsFlip S]

theorem baseChange_fwide (b : Budget ι) (B : ι → AxBlock A I) :
    (W.baseChange F h).fwide b B = W.fwide b B ⋙ F.vp (h.via fun i => (B i).s) := rfl

variable {W} in
def Eqv.fwideIso (e : Eqv W V) (b : Budget ι) (B : ι → AxBlock A I) :
    W.fwide b B ≅ V.fwide b B :=
  Functor.isoWhiskerLeft _ (e.diagramIso b fun i => (B i).s)

variable [IsOrderedAddMonoid P] [Apart P]

theorem framed_baseChange [W.Framed] : (W.baseChange F h).Framed where
  point B := by
    rw [baseChange_wide]
    exact post_frame (W.isProjectiveFrame_min B) _
  family b B := by
    rw [baseChange_fwide]
    exact post_frame (W.fisProjectiveFrame_min b B) _

variable {W} in
theorem Eqv.framed (e : Eqv W V) [W.Framed] : V.Framed where
  point B := iso_frame (W.isProjectiveFrame_min B) (e.wideIso B)
  family b B := iso_frame (W.fisProjectiveFrame_min b B) (e.fwideIso b B)

variable {W} in
theorem Eqv.framed_iff (e : Eqv W V) : W.Framed ↔ V.Framed :=
  ⟨fun _ => e.framed, fun _ => e.symm.framed⟩

variable [Edges S] [Triangles S] [GuardSite P S]
variable [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

theorem goodFrame_baseChange [W.GoodFrame] : (W.baseChange F h).GoodFrame where
  point B := by
    rw [baseChange_wide]
    exact post_frame (W.isProjectiveFrame B) _
  family b B := by
    rw [baseChange_fwide]
    exact post_frame (W.fisProjectiveFrame b B) _

variable {W} in
theorem Eqv.goodFrame (e : Eqv W V) [W.GoodFrame] : V.GoodFrame where
  point B := iso_frame (W.isProjectiveFrame B) (e.wideIso B)
  family b B := iso_frame (W.fisProjectiveFrame b B) (e.fwideIso b B)

variable {W} in
theorem Eqv.goodFrame_iff (e : Eqv W V) : W.GoodFrame ↔ V.GoodFrame :=
  ⟨fun _ => e.goodFrame, fun _ => e.symm.goodFrame⟩

end ScalarCore
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
