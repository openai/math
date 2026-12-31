module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor

/-!
# Divisor binary operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

namespace Divisor

variable {A : Slots G ι S}

/-- Composition law for an ordered sum of divisors. -/
structure IsSum (X Y Z : A.Divisor) : Prop where
  deg : Z.deg = X.deg + Y.deg
  seq {P Q R a b} : X.Rep P Q a → Y.Rep Q R b → Z.Rep P R (a ≫ₖ b)

open Classical in
instance : Add A.Divisor :=
  ⟨fun X Y => if h : ∃ Z, X.IsSum Y Z then h.choose else X⟩

open Classical in
instance : Min A.Divisor :=
  ⟨fun X Y => if h : ∃ Z, IsGLB {X, Y} Z then h.choose else X⟩

open Classical in
instance : Sub A.Divisor :=
  ⟨fun X Y => if h : ∃ Z, X = (X ⊓ Y) + Z then h.choose else X⟩

instance : Max A.Divisor :=
  ⟨fun X Y => X + (Y - X)⟩

variable {X Y : A.Divisor}

theorem isSum_add (h : ∃ Z, X.IsSum Y Z) : X.IsSum Y (X + Y) := by
  classical
  change X.IsSum Y (if h : ∃ Z, X.IsSum Y Z then h.choose else X)
  rw [dite_eq_left h]
  exact h.choose_spec

theorem isGLB_inf (h : ∃ Z, IsGLB {X, Y} Z) : IsGLB {X, Y} (X ⊓ Y) := by
  classical
  change IsGLB {X, Y} (if h : ∃ Z, IsGLB {X, Y} Z then h.choose else X)
  rw [dite_eq_left h]
  exact h.choose_spec

theorem sub_spec (h : ∃ Z, X = (X ⊓ Y) + Z) : X = (X ⊓ Y) + (X - Y) := by
  classical
  change X = (X ⊓ Y) + (if h : ∃ Z, X = (X ⊓ Y) + Z then h.choose else X)
  rw [dite_eq_left h]
  exact h.choose_spec

end Divisor
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
