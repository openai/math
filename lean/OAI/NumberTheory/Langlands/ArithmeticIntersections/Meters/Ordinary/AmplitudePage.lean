module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPacking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixGrant

/-!
# Ordinary fixed shots on precisely this panel of F readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Selection Drawer Epoch

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Ordinary

open Story First _root_.NumberField
variable {o : OrdFrame} (t : PosReal) (c : Case o)
variable (n : ℕ) (l : Listener) (m h : ℝ)

lemma soft_strip :
    (drum o t).softShot c n l m h =
      (panel o t n).strip (Power (c.m.ι n) (CaseData.cube c n).lab) (fun i =>
        let x := (CaseData.cube c n).dil i.width
        echo _ (Amplitude.one l.r (fun s => x.radio ((l.e s).ang _))
          x.a x.b (feather n) (reds m i) (reds h i))) := by
  simp only [Panel.strip,panel,Rollup,Wheel.mono_spin]
  rfl

lemma basis_strip {I : Type} [Fintype I] (b : Module.Basis I ℤ (𝓞 c.F)) :
    Remix.remix (drum o t) c b true n l m h =
      (panel o t n).strip (Power (c.m.ι n) (CaseData.cube c n).lab) (fun i =>
        let x := (CaseData.cube c n).dil i.width
        echo _ (Amplitude.one l.r (fun s => x.relay b ((l.e s).ang _))
          x.a x.b (feather n) (reds m i) (reds h i))) := by
  simp only [Panel.strip,panel,Rollup,Wheel.mono_spin]
  rfl

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
