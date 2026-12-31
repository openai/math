module

public import OAI.NumberTheory.Langlands.BUP.UltraPre

/-! # Components on pre-objects -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open DG CategoryTheory

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)

/-- H⁰ component. -/
def speck {x y : K.pre.Obj} (f : x ⟶ y) (i) : x.1 i ⟶ y.1 i := (K.eval i).h.map f

variable {x y z : K.pre.Obj}

theorem speck_ext {f g : x ⟶ y} (e : ∀ i, K.speck f i = K.speck g i) : f = g :=
  DGCat.pi_hom_ext (X := x.1) (Y := y.1) e

@[simp] theorem speck_comp (f : x ⟶ y) (g : y ⟶ z) (i) :
    K.speck (f ≫ g) i = K.speck f i ≫ K.speck g i :=
  (K.eval i).h.map_comp ..

@[simp] theorem speck_id (i) : K.speck (𝟙 x) i = 𝟙 _ := (K.eval i).h.map_id _

variable (x y)

/-- Lift H⁰ components to a pre-arrow. -/
def speckles (f : ∀ i, x.1 i ⟶ y.1 i) : x ⟶ y :=
  DGCat.piHom (X := x.1) (Y := y.1) f

@[simp] theorem speck_speckles (f : ∀ i, x.1 i ⟶ y.1 i) (i) :
    K.speck (K.speckles x y f) i = f i :=
  DGCat.proj_piHom (X := x.1) (Y := y.1) f i

end OAI.NumberTheory.Langlands.BUP
