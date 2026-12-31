module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPacking

/-!
# The physical shots on precisely this panel of F readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Selection Drawer Epoch BX

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Physical

variable {u : Basis} (d : DialWeight u.single) (t w : PosReal)

/-- At any index, at any Listener, not just our price choices. -/
lemma tent_strip (x : Reading) (σ : Rise) (n : ℕ) (l : Listener) (m h : ℝ) :
    (d.drum t).shotPhys (K u w) x (.tent σ) n l m h =
      (panel d t w n).strip x.lab (fun _ =>
        Amplitude.one l.r (fun s => x.radio ((l.e s).ang _)) x.a x.b σ m h) := by
  simp only [Panel.strip,panel,Wheel.stereo_spin]
  rfl

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
