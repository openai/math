module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic

/-!
# Size of reversal field pairs

ADS ysetup. `DNorm` combines the X norm for the wave and L²
for the elliptic part. As with X, use on data in a specific domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM
variable [Period]

/-- Domain for `DNorm`. -/
def Drawable (x : RunField) : Prop :=
  Fits (full 1) (wavePart x) ∧ Fits 1 (ellPart x)

/-- Size of pair. -/
def DNorm [Action.KitPt] (x : RunField) : ℝ :=
  Front.X Action.opPath (wavePart x) + wnorm 1 (ellPart x)

/-- The corresponding gauge. -/
def DGauge [Action.KitPt] : Gauge RunField :=
  ⟨fun x r => Drawable x ∧ DNorm x ≤ r⟩

namespace Drawable
variable {x y : RunField}

theorem zero : Drawable 0 := by
  rw [Drawable, map_zero, map_zero]
  exact ⟨.zero, .zero⟩

theorem add (hx : Drawable x) (hy : Drawable y) : Drawable (x + y) := by
  rw [Drawable, map_add, map_add]
  exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩

theorem neg (hx : Drawable x) : Drawable (-x) := by
  rw [Drawable, map_neg, map_neg]
  exact ⟨hx.1.neg, hx.2.neg⟩

theorem sub (hx : Drawable x) (hy : Drawable y) : Drawable (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem smul (hx : Drawable x) (a : ℂ) : Drawable (a • x) := by
  rw [Drawable, map_smul, map_smul]
  exact ⟨hx.1.smul _, hx.2.smul _⟩

theorem rsmul (hx : Drawable x) (a : ℝ) : Drawable (a • x) := by
  simpa only [Complex.coe_smul] using hx.smul (a : ℂ)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → RunField} (h : ∀ i ∈ s, Drawable (x i)) :
    Drawable (∑ i ∈ s, x i) := by
  rw [Drawable, map_sum, map_sum]
  exact ⟨Fits.sum fun i hi => (h i hi).1, Fits.sum fun i hi => (h i hi).2⟩

end Drawable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
