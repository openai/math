module
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Algebra of a decoder modulo negligible error
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count

variable {Z X T : Type*} [AddCommGroup Z] [AddCommGroup X] [AddCommGroup T]

structure Codec (t : Z →+ T) (D : Z → X) (H : AddSubgroup X)
    (B : X → Prop) (R : X → T) : Prop where
  carry (a b) : D (a+b) - (D a + D b) ∈ H
  ker (a) : D a ∈ H ↔ t a = 0
  read {x} (hx : B x) : ∃ a, x - D a ∈ H ∧ R x = t a

namespace Codec

variable {t : Z →+ T} {D : Z → X} {H : AddSubgroup X} {B : X → Prop} {R : X → T}
variable (c : Codec t D H B R)
private theorem mem_iff {x y} (h : x-y ∈ H) : x ∈ H ↔ y ∈ H :=
  ⟨fun hx => by simpa using H.sub_mem hx h, fun hy => by simpa using H.add_mem h hy⟩

include c

private theorem decode_eq (a b : Z) : D a - D b ∈ H ↔ t a = t b := by
  have h := c.carry (a-b) b
  rw [sub_add_cancel, add_comm (D _), ← sub_sub] at h
  rw [mem_iff h, c.ker, map_sub, sub_eq_zero]

variable {x y : X}

theorem read_test (hx : B x) (a : Z) : R x = t a ↔ x - D a ∈ H := by
  obtain ⟨b,hb,e⟩ := c.read hx
  rw [e, ← c.decode_eq]
  exact (mem_iff (by simpa using hb)).symm

theorem read_eq (hx : B x) (hy : B y) : R x = R y ↔ x-y ∈ H := by
  obtain ⟨b,hb,e⟩ := c.read hy
  rw [e, c.read_test hx]
  exact mem_iff (by simpa using hb)

theorem read_add (hx : B x) (hy : B y) (ha : B (x+y)) :
    R (x+y) = R x + R y := by
  obtain ⟨a,h₁,e₁⟩ := c.read hx
  obtain ⟨b,h₂,e₂⟩ := c.read hy
  rw [e₁, e₂, ← map_add, c.read_test ha]
  have h := H.add_mem h₁ h₂
  rw [← add_sub_add_comm] at h
  simpa using H.sub_mem h (c.carry a b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Codec
