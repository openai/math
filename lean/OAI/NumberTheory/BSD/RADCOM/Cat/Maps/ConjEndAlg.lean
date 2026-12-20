module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Linearity of conjugation on endomorphism rings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

variable {C : Sheet} {X Y : C.Ob}

namespace Arr.Iso

variable {f : C.Arr} (h : f.Iso) (K : Type*) [Field K] [C.Linear K] (t : f :ₒ X ⟶ Y)

def conjEndAlg : X.End ≃ₐ[K] Y.End where
  __ := h.conjEnd t
  commutes' c := by
    change h.conjEnd t _ = _
    apply Hom.ext
    rw [arr_conjEnd, Hom.arr_algebraMap, Hom.arr_algebraMap]
    rw [← comp_assoc, comp_sca c t.src, smul_comp, h.comp_inv, smul_id, t.tgt]

@[simp] theorem conjEndAlg_apply (a : X.End) : h.conjEndAlg K t a = h.conjEnd t a := rfl
@[simp] theorem conjEndAlg_symm_apply (b : Y.End) :
    (h.conjEndAlg K t).symm b = (h.conjEnd t).symm b := rfl

end Arr.Iso


end OAI.NumberTheory.BSD.RADCOM.Sheet
