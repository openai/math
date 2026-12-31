module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# A small specialization in the constant-cost hypothesis of `Theory.scrolls`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}


variable [IsAlgClosed (Tilt p (Cp p))]
variable {D : Type} [AddCommGroup D]
open MeasureTheory

/-- Cost is constant if the step colengths are constant on classical points. -/
theorem Scroll.Writes.cost_eq
    {c : Scroll V D} {U : K → DShell p D} {w}
    (h : c.Writes U w)
    {y z} (hy : pt y ∈ V) (hz : pt z ∈ V)
    (hc : ∀ u ∈ slit p,
      boxOut p (std p _) ((c.nib u).cut y) = boxOut p (std p _) ((c.nib u).cut z)) :
    (physical p D).cost (U y) = (physical p D).cost (U z) := by
  unfold Geometry.cost
  have hx u x : boxOut p ((c.nib u).cut x) (std p _) = 0 :=
    boxOut_zero inf_le_left
  let stdL := std p (DA p D)
  let g (X Y : DShell p D) := ∫ u in slit p, Real.exp u * boxGap p (X u) (Y u)
  change g (fun _ => stdL) (U y) - g (U y) (fun _ => stdL) =
    g (fun _ => stdL) (U z) - g (U z) (fun _ => stdL)
  apply congrArg₂ (· - ·) <;>
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_ <;>
    rw [h.shape y hy u hu, h.shape z hz u hu, boxGap, boxGap]
  · rw [hc u hu]
  · rw [hx, hx]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
