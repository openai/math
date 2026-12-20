module

public import OAI.NumberTheory.BSD.C03.Tensor
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.Cat.Exact

/-! Trivial self-braid. -/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {C D : Stage} [C.Tensor] [D.Tensor] {X Y : C.Obj}

theorem Obj.Iso.fixed_iff {E : Stage} {Z W : E.Obj} (e : Z ≅ₒ W)
    {f : Z ⟶ₒ Z} {g : W ≅ₒ W} (h : e.hom ∘ₒ f = g.hom ∘ₒ e.hom) :
    f = Z.id ↔ g = .refl _ := by
  rw [← Hom.cancel_left e.bijective.1, h, Hom.comp_id]
  constructor
  · intro hg
    exact Iso.ext_hom ((Hom.cancel_right e.bijective.2).mp hg)
  · intro hg
    rw [hg]; rfl

theorem Obj.Iso.braid_self_iff (e : X ≅ₒ Y) :
    X.braid X = .refl _ ↔ Y.braid Y = .refl _ := by
  rw [← fixed_iff (e.tens e) (Obj.braid_nat e.hom e.hom).symm]
  exact ⟨fun h => by rw [h]; rfl, fun h => Iso.ext_hom h⟩

variable (F : C.AddFun D) [F.Monoidal]

theorem AddFun.image_braid_self_iff (X) :
    F.map (X.braid X).hom = (F.obj _).id ↔
      (F.obj X).braid (F.obj X) = .refl _ :=
  Iso.fixed_iff (F.tensIso X X) (AddFun.Monoidal.braid X X)

theorem AddFun.braid_self (h : X.braid X = .refl _) :
    (F.obj X).braid (F.obj X) = .refl _ := by
  rw [← F.image_braid_self_iff, h]
  exact F.map_id _

end OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.AC

theorem Bundle.braid_self_iff {A : AC} [A.Tensor] (B : A.Bundle) :
    B.obj.braid B.obj = .refl _ ↔ B.fiber.braid B.fiber = .refl _ := by
  rw [← B.fiberIso.braid_self_iff, ← A.η.image_braid_self_iff,
    ← A.η.map_id, (A.η_injective (B ⊗ᵦ B).free).eq_iff]
  exact ⟨fun h => by rw [h]; rfl, fun h => Obj.Iso.ext_hom h⟩

end OAI.NumberTheory.BSD.AC
