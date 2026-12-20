module

public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Coherent tensor categories
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage Obj Function

/-- The tensor structure on an arithmetic category.
Rational linearity follows from the torsion condition on the generic unit. -/
class Tensor (A : AC) where
  [tensorG : A.G.Tensor]
  [tensorC : A.C.Tensor]
  [volG : A.G.TensorVol]
  [flatG : A.G.TensorFlat]
  [monoidal : A.η.Monoidal]
  tf_unit : TF A.C.unit
  tf_tens {X Y : A.C.Obj} : TF X → TF Y → TF (X ⊗ₒ Y)
  flat {X : A.C.Obj} : TF X → X.Flat
  degree_tens {X : A.C.Obj} (hx : TF X) (Y : A.C.Obj) :
    A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y
  unit_injective (n : ℕ) : Injective ((n+1) • A.G.unit.id)

attribute [implicit_reducible] Tensor.tensorG Tensor.tensorC Tensor.monoidal
attribute [instance] Tensor.tensorG Tensor.tensorC Tensor.volG Tensor.flatG Tensor.monoidal

variable (A : AC) [A.Tensor]

instance : A.C.TensorVol where
  vol_unit := by
    rw [← A.vol_η, A.η.unitIso.vol_eq, TensorVol.vol_unit]
  vol_tens X Y := by
    rw [← A.vol_η, (A.η.tensIso X Y).vol_eq, TensorVol.vol_tens,
      A.vol_η, A.vol_η]

@[implicit_reducible] def unit : A.Bundle where
  obj := A.C.unit
  fiber := A.G.unit
  link := A.η.unitLink
  free := Tensor.tf_unit

namespace Bundle

variable {A}

@[implicit_reducible] def tens (B D : A.Bundle) : A.Bundle where
  obj := B.obj ⊗ₒ D.obj
  fiber := B.fiber ⊗ₒ D.fiber
  link := B.link.tens D.link
  free := Tensor.tf_tens B.free D.free

infixr:72 " ⊗ᵦ " => BSD.AC.Bundle.tens

@[implicit_reducible] def pack {n : ℕ} (B : Fin n → A.Bundle) : A.Bundle where
  obj := Obj.pack (fun i => (B i).obj)
  fiber := Obj.pack (fun i => (B i).fiber)
  link := AddFun.Link.pack (fun i => (B i).link)
  free := by
    apply TF.of_injective _ _ (Obj.packFoldIso _).symm.bijective.1
    induction n with
    | zero => exact Tensor.tf_unit
    | succ n ih =>
      exact Tensor.tf_tens (B 0).free (ih fun i => B i.succ)

@[implicit_reducible] def tensor {ι : Type*} [Finite ι] (B : ι → A.Bundle) : A.Bundle :=
  pack fun i => B (Cat.enumFin ι i)

variable (B D : A.Bundle)

theorem flat : B.obj.Flat := Tensor.flat B.free

instance : B.obj.tensLeft.Exact := B.flat

@[simp] theorem rank_unit : A.unit.rank = 1 := TensorVol.vol_unit

@[simp] theorem rank_tens : (B ⊗ᵦ D).rank = B.rank * D.rank :=
  TensorVol.vol_tens _ _

theorem degree_tens (Y : A.C.Obj) :
    A.degree (B.obj ⊗ₒ Y) = B.mass * Y.vol + B.rank * A.degree Y := by
  rw [← B.vol_obj]
  exact Tensor.degree_tens B.free Y

@[simp] theorem mass_tens :
    (B ⊗ᵦ D).mass = B.mass * D.rank + B.rank * D.mass := by
  rw [← D.vol_obj]
  exact B.degree_tens D.obj

@[simp] theorem mass_unit : A.unit.mass = 0 := by
  have h : (A.unit ⊗ᵦ A.unit).mass = A.unit.mass :=
    A.degree_iso A.C.unit.unitLeft
  rw [mass_tens, rank_unit, mul_one, one_mul] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

end Bundle
end OAI.NumberTheory.BSD.AC
