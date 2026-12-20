module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras

import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor

/-!
# Linear returns

A return pinning the scalar arrows on the unit object is automatically
linear, by tensor compatibility. In particular linearity holds eventually
for any given small field.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Filter

variable [UPTheory] {ι : Type} {U : Ultrafilter ι}
  {C : Sheet} [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
  (K : Type*) [Field K] [C.Linear K] [C.Compatible K]

public theorem Ret.linear_of_keeps_sca (r : C.Ret U)
    (h : ∀ a : K, r.Keeps ((1 : C.Ob).sca a)) : r.φ.Linear K := by
  refine ⟨fun X d a => ?_⟩
  have e := (h a).arr_eq
  have ho := r.φ.unit_on.src
  rw [r.unit] at ho
  have ho' : r.φ.ob 1 = 1 := by simpa using ho.symm
  rw [UP.arr_sca UP.fits_one, UP.ob_one, r.φ.arr_sca_unit (r.φ.dom_all _),
    ho', Ob.id_one, mul_one] at e
  rw [r.φ.arr_sca_unit d, e, ← Ob.sca_eq]

variable (U C)

/-- Returns are eventually linear. -/
public theorem eventually_returns_linear [Small.{0} K] :
    ∀ᶠ r in C.returns U, r.φ.Linear K := by
  have : ∀ᶠ r in C.returns U, ∀ a : K, r.Keeps ((1 : C.Ob).sca a) :=
    returns_all fun _ => eventually_keeps ..
  exact this.mono fun r h => r.linear_of_keeps_sca _ h

end OAI.NumberTheory.BSD.RADCOM.Sheet
