module

public import OAI.NumberTheory.Langlands.DG.DGCat.Complete
public import OAI.NumberTheory.Langlands.DG.ShiftH

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

variable [Stable C] (n : ℤ) (X Y : C.Obj)

theorem shiftF_bijective :
    Function.Bijective ((C.shiftF n).h.map : (X ⟶ Y) → _) := by
  let s := C.shift X n
  let t := C.shift Y n
  let e₁ : n = 0+n := (zero_add n).symm
  let e : (X ⟶ Y) ≃ₗ[ℚ] (s.obj ⟶ t.obj) :=
    s.preEquiv Y e₁ ≪≫ₗ t.postEquiv s.obj e₁
  have h : (C.shiftF n).h.map = (e : (X ⟶ Y) → _) := by
    funext f
    obtain ⟨f,rfl⟩ := C.π_surjective f
    let x := t.postCycles _ e₁ (s.preCycles _ e₁ f)
    change C.π ((C.shiftF n).zmap f) = C.π x
    exact congrArg C.π (Subtype.ext (shiftF_zmap n f))
  rw [h]
  exact e.bijective

theorem shiftF_equivalence : (C.shiftF n).h.IsEquivalence where
  faithful := ⟨fun h => (shiftF_bijective n _ _).injective h⟩
  full := ⟨(shiftF_bijective n _ _).surjective⟩
  essSurj := ⟨fun Y => by
    let s := C.shift Y (-n)
    exact ⟨s.obj,⟨(C.shift _ n).iso (s.symm.cast (neg_neg n))⟩⟩⟩

end DGCat
end OAI.NumberTheory.Langlands.DG
