module

public import OAI.NumberTheory.Langlands.LMSRegular

/-!
# Positive row case distinction
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open scoped Ac

section
variable {C : Ac} [Tensor C] [Rows C] [Rows.Regular C]

/-- Defining on wires, separating out zero objects. -/
@[elab_as_elim]
noncomputable def wireCases {motive : C → Sort*} (X : C)
    (zero : ∀ X, IsZeroA X → motive X) (row : ∀ A : Row C, motive A.obj) : motive X :=
  open scoped Classical in
  if h : IsZeroA X then zero X h else row (Row.of h)

variable {motive : C → Sort*}
  (zero : ∀ X, IsZeroA X → motive X) (row : ∀ A : Row C, motive A.obj)

theorem wireCases_zero {X : C} (h : IsZeroA X) :
    wireCases (motive := motive) X zero row = zero X h := dite_eq_left h

@[simp] theorem wireCases_obj (A : Row C) :
    wireCases (motive := motive) A.obj zero row = row A := by
  rcases A with ⟨X,g,hg⟩
  obtain rfl : g = 1 := Subsingleton.elim ..
  exact dite_eq_right (Row.not_isZero ⟨X,1,hg⟩)

end

open bip

section
variable {C : Ac} {X Y : C}

def inlIso (X : C) (h : IsZeroA Y) : IsoA X (bip X Y) where
  hom := inl
  inv := fst
  hom_inv := inl_fst X Y
  inv_hom := by
    conv_rhs => rw [← total]
    rw [h.eq_to snd, Mor.zero_seq, add_zero]

def inrIso (h : IsZeroA X) (Y : C) : IsoA Y (bip X Y) where
  hom := inr
  inv := snd
  hom_inv := inr_snd X Y
  inv_hom := by
    conv_rhs => rw [← total]
    rw [h.eq_to fst, Mor.zero_seq, zero_add]

variable [Tensor C]

theorem zeroTensor (h : IsZeroA X) (Y : C) : IsZeroA (X ⊗ₒ Y) :=
  (tRight Y).map_isZero h

theorem tensorZero (X : C) (h : IsZeroA Y) : IsZeroA (X ⊗ₒ Y) :=
  (tLeft X).map_isZero h

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
