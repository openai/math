module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Pair
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Venue

/-!
# Patch calculation for paired placements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Venue.Patch

open Sheet

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type} {V : Venue C ι}
variable {B H : C.Ob} {x y z : V.Patch B} {u v : V.Patch H}

theorem revTest (d : x ♢ y) (e : x ⋈ y ♢ u) :
    (x ⋈ y ⋈ u).incl.comp (Slot.revTest B H) = (y ⋈ x ⋈ u).incl :=
  ((Oriented.swap d.symm).prod (Oriented.refl u) (by wt) (by wt)).incl

theorem test₁ (d : x ♢ y) (e : u ♢ v) (f : z ♢ u ⋈ v) (g : x ⋈ y ♢ z ⋈ (u ⋈ v)) :
    (x ⋈ y ⋈ (z ⋈ (u ⋈ v))).incl.comp (Slot.test₁ B H) = (x ⋈ z ⋈ u).incl := by
  rwₒ [Slot.test₁, ← Slot.comp_assoc, mid, ← Slot.comp_assoc, assoc,
    ← Slot.comp_assoc, assoc, right]

theorem test₂ (d : x ♢ y) (e : u ♢ v) (f : z ♢ u ⋈ v) (g : x ⋈ y ♢ z ⋈ (u ⋈ v)) :
    (x ⋈ y ⋈ (z ⋈ (u ⋈ v))).incl.comp (Slot.test₂ B H) = (y ⋈ z ⋈ v).incl := by
  rwₒ [Slot.test₂, ← Slot.comp_assoc, assoc', ← Slot.comp_assoc, left,
    ← Slot.comp_assoc, assoc, ← Slot.comp_assoc, assoc, mid]

theorem ampTest {X S : C.Ob} {x y : V.Patch X} {p q : V.Patch S}
    (d : x ♢ p) (e : y ♢ q) (f : x ⋈ p ♢ y ⋈ q) (g : x ⋈ p ⋈ (y ⋈ q) ♢ u) :
    (x ⋈ p ⋈ (y ⋈ q) ⋈ u).incl.comp (Slot.ampTest X S H) = (x ⋈ y).incl := by
  rwₒ [Slot.ampTest, ← Slot.comp_assoc, right, amp]

end OAI.NumberTheory.BSD.RADCOM.Split.Venue.Patch
