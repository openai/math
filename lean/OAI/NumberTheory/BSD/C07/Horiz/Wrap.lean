module

public import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Bundle arrow helpers

`wrap` and `reverse` are total operations used to specify comparison
arrows independently of invertibility and integrality proofs.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open ShaFiniteness ShaFiniteness.Stage AC Bundle Function
open scoped Classical

variable {A : AC} {X Y : A.Bundle}

/-- Lift if possible, else zero. -/
def wrap (X Y : A.Bundle) (f : X.fiber ⟶ₒ Y.fiber) : X ⟶ᵦ Y :=
  if h : X.Integral Y f then h.lift else 0

theorem wrap_fiber {f} (h : X.Integral Y f) : (wrap X Y f).fiber = f := by
  rw [wrap, dite_eq_left h, Integral.lift_fiber]

/-- Reverse if possible, else zero. -/
def reverse (f : X ⟶ᵦ Y) : Y ⟶ᵦ X :=
  if h : Bijective f.obj then (f.toIso h).symm.hom else 0

theorem reverse_eq {f : X ⟶ᵦ Y} (h : Bijective f.obj) :
    reverse f = (f.toIso h).symm.hom := dite_eq_left h

theorem bijective_reverse {f : X ⟶ᵦ Y} (h : Bijective f.obj) :
    Bijective (reverse f).obj := by
  rw [reverse_eq h]
  exact (f.toIso h).symm.obj.bijective

theorem reverse_comp {f : X ⟶ᵦ Y} (h : Bijective f.obj) :
    reverse f ∘ᵦ f = X.id := by
  rw [reverse_eq h]
  exact (f.toIso h).symm_hom_hom

theorem comp_reverse {f : X ⟶ᵦ Y} (h : Bijective f.obj) :
    f ∘ᵦ reverse f = Y.id := by
  rw [reverse_eq h]
  exact (f.toIso h).hom_symm_hom

end OAI.NumberTheory.BSD.Horiz
