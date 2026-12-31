module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.BasinExists
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.TinVal

/-!
# Gauss realization in a complete extension.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]
variable {d : Disk (Tilt p (Cp p))} (b : Basin (Fog d))

def fogSame (d : Disk K) : Same K (Fog d) where
  i := algebraMap K _
  iso := norm_embed d
  value := same_value_group d

theorem basin_exists (d : Disk K) : Nonempty (Basin (Fog d)) :=
  Basin.exists (fogSame d)

namespace Basin

def field : Same K b.L := (fogSame d).trans b.same

def pt : b.L := b.same.i (eta d)

lemma gauss (z : K) : ‖b.pt - b.field.i z‖ = d.g z := by
  change ‖b.same.i (eta d) - b.same.i (algebraMap K _ z)‖ = _
  rw [← map_sub, b.same.iso, eta_norm]

def ball : unitBall (Fog d) →+* unitBall b.L :=
  (b.same.i.comp (unitBall _).subtype).codRestrict _
    (fun a ↦ (b.same.iso a.val).trans_le a.property)

abbrev Sky := WittVector p (unitBall b.L)

instance : Algebra A b.Sky :=
  ((WittVector.map b.ball).comp (algebraMap A (Haze d))).toAlgebra

def high : Haze d →ₐ[A] b.Sky :=
  ⟨WittVector.map b.ball, fun _ ↦ rfl⟩

lemma value_high (a : Haze d) : tinVal p (b.high a) = hazeVal d a := by
  have : ‖(b.high a).coeff 0‖ = ‖a.coeff 0‖ := b.same.iso _
  rw [tinVal, this, hazeVal]

end Basin
