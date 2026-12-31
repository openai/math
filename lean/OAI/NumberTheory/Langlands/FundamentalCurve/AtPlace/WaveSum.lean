module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Symmetric
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.ClassicalKernel

/-!
# Picard pushes of symmetric contact waves
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.MeasureTheory Set GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} (P : Prolong K ι v)

def pic : P.D →ₜ* IdeleClass F :=
  (picard K ι).comp ⟨P.D.subtype,continuous_subtype_val⟩

lemma pic_apply (d : P.D) : pic P d = picard K ι d.val := by
  rfl

lemma time_pic [Picard K] (d : P.D) : IdeleClass.time F (pic P d) = P.time d :=
  by rw [pic_apply,Picard.time]; rfl

variable (K) [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- The global Picard wave expressed as sum over local contacts. -/
class WaveSum : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : ∀ v : Place F, Prolong K ι v)
    {s : Set (IdeleClass F)} (hs : MeasurableSet s) (ho : 1 ∉ s) :
    (∑' v, symmWave (P v) (pic (P v) ⁻¹' s)) =
      ∑' v : Place F, localKernel v.Comp (IdeleClass.single v ⁻¹' s)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
