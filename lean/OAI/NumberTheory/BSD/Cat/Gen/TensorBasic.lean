module
public import OAI.NumberTheory.BSD.Cat.Gen.SMC
public import OAI.NumberTheory.BSD.Cat.SMC.Comp
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Composition of monoidal functors on additive seeds

Uses generic SMC composition. Tensors and units of composites are
definitionally the corresponding composites (including as isos).
Note though composing *again* or converting through `toModel` etc
may give only propositional equalities.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.Cat

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

variable {S T U : AddSeed} {C D : Stage}
variable [S.Tensor] [T.Tensor] [U.Tensor] [C.Tensor] [D.Tensor]

section

variable {X X' X'' Y Y' Y'' : S.Obj} (S)

theorem zero_tens (g : Y ⟶ₚ Y') : (0 : X ⟶ₚ X') ⊗ₘₚ g = 0 :=
  add_left_cancel (a := (0 : X ⟶ₚ X') ⊗ₘₚ g) (by rw [← add_tens, zero_add, add_zero])

theorem tens_zero (f : X ⟶ₚ X') : f ⊗ₘₚ (0 : Y ⟶ₚ Y') = 0 :=
  add_left_cancel (a := f ⊗ₘₚ (0 : Y ⟶ₚ Y')) (by rw [← tens_add, zero_add, add_zero])

def tensHom (f : X ⟶ₚ X') : (Y ⟶ₚ Y') →+ (X ⊗ₚ Y ⟶ₚ X' ⊗ₚ Y') :=
  ⟨⟨fun g => f ⊗ₘₚ g, S.tens_zero f⟩, S.tens_add f⟩

def homTens (g : Y ⟶ₚ Y') : (X ⟶ₚ X') →+ (X ⊗ₚ Y ⟶ₚ X' ⊗ₚ Y') :=
  ⟨⟨fun f => f ⊗ₘₚ g, S.zero_tens g⟩, fun _ _ => S.add_tens _ _ g⟩

theorem tens_comp_tens (f' : X' ⟶ₚ X'') (g' : Y' ⟶ₚ Y'') (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    f' ⊗ₘₚ g' ∘ₚ f ⊗ₘₚ g = (f' ∘ₚ f) ⊗ₘₚ (g' ∘ₚ g) :=
  (S.tens_comp _ _ _ _).symm

variable {S}
theorem Iso.tens_hom (e : X ≅ₚ X') (d : Y ≅ₚ Y') :
    (e.tens d).hom = e.hom ⊗ₘₚ d.hom := rfl
theorem Iso.tens_inv (e : X ≅ₚ X') (d : Y ≅ₚ Y') :
    (e.tens d).inv = e.inv ⊗ₘₚ d.inv := rfl

end

namespace AddFun

instance : (id S).Monoidal :=
  monoidalOfSMC _ (inferInstance : (SMC.Fun.identity S.smc).Monoidal)

theorem id_tensIso (X Y : S.Obj) :
    (id S).tensIso X Y = .refl _ := rfl

theorem id_unitIso :
    (id S).unitIso = .refl _ := rfl

section
variable (G : T.AddFun U) (F : S.AddFun T) [G.Monoidal] [F.Monoidal]

instance : (G.comp F).Monoidal :=
  monoidalOfSMC _ (inferInstance : (G.toSMC.comp F.toSMC).Monoidal)

theorem comp_tensIso (X Y : S.Obj) :
    (G.comp F).tensIso X Y =
      (G.mapIso (F.tensIso X Y)).trans (G.tensIso (F.obj X) (F.obj Y)) := rfl

theorem comp_unitIso :
    (G.comp F).unitIso = (G.mapIso F.unitIso).trans G.unitIso := rfl

end

end AddFun

namespace Model

section
variable (G : T.Model C) (F : S.AddFun T) [G.Monoidal] [F.Monoidal]

instance : (G.pre F).Monoidal :=
  monoidalOfSMC _ (inferInstance : (G.toSMC.comp F.toSMC).Monoidal)

theorem pre_tensIso (X Y : S.Obj) :
    (G.pre F).tensIso X Y =
      (G.mapIso (F.tensIso X Y)).trans (G.tensIso (F.obj X) (F.obj Y)) := rfl

theorem pre_unitIso :
    (G.pre F).unitIso = (G.mapIso F.unitIso).trans G.unitIso := rfl

end

section
variable (F : S.Model C) (G : Stage.AddFun C D) [F.Monoidal] [G.Monoidal]

instance : (F.post G).Monoidal :=
  monoidalOfSMC _ (inferInstance : (G.toSMC.comp F.toSMC).Monoidal)

theorem post_tensIso (X Y : S.Obj) :
    (F.post G).tensIso X Y =
      (G.mapIso (F.tensIso X Y)).trans (G.tensIso (F.obj X) (F.obj Y)) := rfl

theorem post_unitIso :
    (F.post G).unitIso = (G.mapIso F.unitIso).trans G.unitIso := rfl

end

end Model
end OAI.NumberTheory.ShaFiniteness.AddSeed
