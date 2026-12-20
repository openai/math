module

public import OAI.NumberTheory.BSD.Cat.TensPiBasic
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
import OAI.NumberTheory.BSD.Cat.LinkCut

/-! Distributing tensor over finite products in both arguments. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} [C.Tensor] [D.Tensor] {ι κ : Type} [Finite ι] [Finite κ]

namespace Obj

variable (X : ι → C.Obj) (Y : κ → C.Obj)

def piTensPi : C.pi X ⊗ₒ C.pi Y ≅ₒ C.pi (fun i : ι × κ => X i.1 ⊗ₒ Y i.2) :=
  (piTens X _).trans <|
    (Iso.pi fun i => tensPi (X i) Y).trans (piProd fun i : ι × κ => X i.1 ⊗ₒ Y i.2).symm

lemma piTensPi_apply (a) (i : ι × κ) :
    piTensPi X Y a i = (eval X i.1 ⊗ₕ eval Y i.2) a := by
  rw [piTensPi, Iso.trans_apply, Iso.trans_apply, piProd_symm_apply]
  change ((X i.1).id ⊗ₕ eval Y i.2) ((eval X i.1 ⊗ₕ (C.pi Y).id) a) = _
  simp

lemma eval_piTensPi (i : ι × κ) :
    eval _ i ∘ₒ (piTensPi X Y).hom = eval X i.1 ⊗ₕ eval Y i.2 :=
  Hom.ext fun _ => piTensPi_apply ..

end Obj

namespace AddFun.Link

variable {F : AddFun C D} [F.Monoidal]
variable {X : ι → C.Obj} {Y : κ → C.Obj} {x : ι → D.Obj} {y : κ → D.Obj}

@[xfer] lemma rel_piTensPi (l : ∀ i, F.Link (X i) (x i)) (m : ∀ i, F.Link (Y i) (y i)) :
    ((pi l).tens (pi m)).relIso (pi fun i : ι × κ => (l i.1).tens (m i.2))
      (piTensPi X Y) (piTensPi x y) := by
  apply rel_into_pi
  intro i
  rw [eval_piTensPi, eval_piTensPi]
  exact (rel_eval ..).tens (rel_eval ..)

end AddFun.Link

end OAI.NumberTheory.ShaFiniteness.Stage
