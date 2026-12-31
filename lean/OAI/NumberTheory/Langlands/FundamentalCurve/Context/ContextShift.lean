module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Context

open CategoryTheory

variable {Z : Type} [Monoid Z] {c d : Context Z}

/-- Simultaneous translation of leg values. -/
def shift (c : Context Z) (z : Z) : c ⟶ c := ⟨fun i => ⟨i, z⟩, fun _ _ h => h⟩

@[simp] theorem shift_label (z : Z) (i) : (shift c z).label i = ⟨i, z⟩ := rfl

theorem comp_shift_label (s : d ⟶ c) (z : Z) (i) :
    (s ≫ shift c z).label i = z • s.label i := rfl

@[simp] theorem shift_one (c : Context Z) : shift c 1 = 𝟙 c := rfl

theorem shift_mul (c : Context Z) (z w : Z) : shift c (z * w) = shift c w ≫ shift c z := rfl

/-- Action by simultaneous translations. -/
def shiftHom (c : Context Z) : Z →* End c where
  toFun := shift c
  map_one' := shift_one c
  map_mul' := shift_mul c

theorem shiftHom_apply (z : Z) : (shiftHom c z : c ⟶ c) = shift c z := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Context
