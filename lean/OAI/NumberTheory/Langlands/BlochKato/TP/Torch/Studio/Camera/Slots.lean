module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Fee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera.Dial
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial.Holds

/-!
# Exact slot tells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Camera

variable (c : Camera g μ)

variable [SceneAPI] [PUnits]

lemma slots (full : c.device.Full) (f : Profile c.F.G) (hf : f.Step) :
    c.cartridge.TellsAtFor U.ultra c.F c.W.w (c.a ∘ c.e) c.F.d
      (toDual (c.device.slot c.F c.R.m c.W f)) f.mass := by
  intro d _ t p hp hw
  rw [ge_eval]
  refine Dial.Holds.change uLate (sky_through c.W.w _) hp ((sky_width _).trans hw.symm)
    ⟨fun q hq l h _ ht ho => ?_⟩
  exact Slate.bill_test (R := c.R) (V := c.W) full hf
    (Dial.legal_lit uLate) Dial.lit_le hq l h ht ho


end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
