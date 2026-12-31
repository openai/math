module

public import OAI.NumberTheory.Langlands.Bose.MaskSheet
public import OAI.NumberTheory.Langlands.Bose.InBand

/-! # Temperature-plane window probes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open Classical in
def windowLens (B : Body) (f : ℂ → ℝ) : Lens Space :=
  if f = (B : ℂ → ℝ) then ⟨[]⟩ else
    (Lens.get B f).map (fun e => (pt 0 e.1, e.2))

/-- Probe upgrading a read of observable `y` from total profile `B` to
total profile `f`, assuming `InBand a c B f`. Does not include taps
for `B`. -/
def window (b : ℝ) (B : Body) (f : ℂ → ℝ) {A : Type} [CommRing A] (y : A) :
    Sheet Space A :=
  (windowLens B f).sheet b y

@[simp] theorem window_self (b : ℝ) (B : Body) {A : Type} [CommRing A] (y : A) :
    window b B B y = 1 := by
  rw [window, windowLens, ite_eq_left rfl]
  rfl

end OAI.NumberTheory.Langlands.Bose
