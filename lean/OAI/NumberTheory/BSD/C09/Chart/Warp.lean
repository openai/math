module

public import OAI.NumberTheory.BSD.C09.Chart.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

/-! Warp: binary tensor between palettes in one ambient stage. Data only. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Palette
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Tensor]

structure Warp (P Q R : Palette G) where
  obj : P.Expr → Q.Expr → R.Expr
  iso (x y) : R.obj (obj x y) ≅ₒ P.obj x ⊗ₒ Q.obj y

namespace Warp

variable {P Q R : Palette G}
variable (W : P.Warp Q R) (x : P.Expr) (y : Q.Expr) (x' : P.Expr) (y' : Q.Expr)

def map (f : P.obj x ⟶ₒ P.obj x') (g : Q.obj y ⟶ₒ Q.obj y') :
    R.obj (W.obj x y) ⟶ₒ R.obj (W.obj x' y') :=
  (W.iso x' y').symm.hom ∘ₒ f ⊗ₕ g ∘ₒ (W.iso x y).hom

def mapIso (e : P.obj x ≅ₒ P.obj x') (f : Q.obj y ≅ₒ Q.obj y') :
    R.obj (W.obj x y) ≅ₒ R.obj (W.obj x' y') :=
  (W.iso x y).trans <| (e.tens f).trans (W.iso x' y').symm

end Warp
end OAI.NumberTheory.BSD.Palette
