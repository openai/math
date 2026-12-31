module

public import OAI.NumberTheory.Langlands.DG.Chain.Homology
public import OAI.NumberTheory.Langlands.DG.Grading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

namespace DGCat

variable (C : DGCat) {X Y : C.Obj}

def preChain (u : C.Z X Y) (W) : Chain (C.hom Y W) (C.hom X W) where
  val := C.comp.flip u.1
  deg := by
    intro n x hx
    simpa only [LinearMap.flip_apply,add_zero] using C.comp_deg hx u.2.1
  d x := by
    induction x using Gr.induction with
    | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
    | pure i x hx =>
      dsimp only [LinearMap.flip_apply]
      rw [C.d_comp _ hx,u.2.2,map_zero,smul_zero,add_zero]

def postChain (u : C.Z X Y) (W) : Chain (C.hom W X) (C.hom W Y) where
  val := C.comp u.1
  deg := by
    intro n x hx
    simpa only [zero_add] using C.comp_deg u.2.1 hx
  d x := by
    rw [C.d_comp _ u.2.1,u.2.2]; simp



theorem preChain_apply (u : C.Z X Y) (W) (x) : C.preChain u W x = C.comp x u.1 := rfl
theorem postChain_apply (u : C.Z X Y) (W) (x) : C.postChain u W x = C.comp u.1 x := rfl

theorem preChain_arr (u : C.Z X Y) (W) (x : Y ⟶ W) : (C.preChain u W).arr x = C.π u ≫ x := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rfl
theorem postChain_arr (u : C.Z X Y) (W) (x : W ⟶ X) : (C.postChain u W).arr x = x ≫ C.π u := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rfl

end DGCat
end OAI.NumberTheory.Langlands.DG
