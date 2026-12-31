module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera.Slots
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Pin
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera.Site
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Lamp

/-!
# Wrapping the Display
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

variable {Λ : PlaceTower} (M : Machine (frame g) Λ)

def Clear : Prop :=
  ∀ {X Y : (frame g).plan.rows} (f : Mor X Y), M.d _ (M.gen.map f).ker = 0

variable [SceneAPI]

lemma Slate.cleared (h : Clear M) {R : Slate g μ} {F W} {X} (hx : Legal X)
    (e : X ≤ R.pad F W) : M.d _ (ofDual (R.cut F W M X)) = 0 := by
  rw [cut, fill_eq M (R.tapeChart F W) ((calibrated M).chart (R.tuned hx)) e]
  apply h

variable [PUnits]

lemma Camera.showing (c : Camera g μ) (full : c.device.Full) (h : Clear c.device) :
    Nonempty (Display c.device c.e c.F c.a c.W) :=
  ⟨{
    reel := c.cartridge
    tells := c.tells
    slots := c.slots full
    split _ := c.split _
    cleared {d} _ t := by
      rw [c.ge_eval]
      exact Slate.cleared _ h (R := c.R) (F := c.F) (W := c.W)
        (X := c.window d t) (Dial.legal_lit uLate) Dial.lit_le
    pin hq _ _ hs := c.pin hq hs
    site V u A ha _ _ _ hx := c.site V u A ha hx
  }⟩

lemma project (h : ∀ {g : ℕ} {Λ} (M : Machine (frame g) Λ), Clear M) :
    ScreenAPI where
  exists_display M full e F a ha hr W :=
    Camera.showing ⟨_,M,e,F,a,ha,hr,W⟩ full (h M)
  exists_given _ := beam_exists
  lamp_bound hq _ h := lampBound hq h

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
