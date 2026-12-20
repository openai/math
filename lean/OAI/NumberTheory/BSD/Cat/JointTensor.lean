module
public import OAI.NumberTheory.BSD.Cat.Joint
public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.JointFun
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Tensoring joint mono/epi families
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj
variable {C : Stage} [C.Tensor]
variable {ι κ : Type*} [Finite ι] [Finite κ]
variable {A : ι → C.Obj} {B : κ → C.Obj} {X Y : C.Obj}

namespace JointMono
variable {f : ∀ i, X ⟶ₒ A i} {g : ∀ j, Y ⟶ₒ B j}

theorem tens_id (hf : JointMono f) (hY : Y.Flat) :
    JointMono (fun i => f i ⊗ₕ Y.id) := by
  have := hY.rightExact
  exact hf.map Y.tensRight

theorem id_tens (hg : JointMono g) (hX : X.Flat) :
    JointMono (fun j => X.id ⊗ₕ g j) := by
  have := hX.leftExact
  exact hg.map X.tensLeft

theorem tens_fg (hf : JointMono f) (hg : JointMono g)
    (hA : ∀ i, (A i).Flat) (hY : Y.Flat) :
    JointMono (fun ij : ι × κ => f ij.1 ⊗ₕ g ij.2) := by
  refine of_eq_zero fun _ h => (hf.tens_id hY).eq_zero fun i =>
    (hg.id_tens (hA i)).eq_zero fun j => ?_
  have hh := h (i, j)
  rw [Hom.tens_fg] at hh
  exact hh

theorem tens_gf (hf : JointMono f) (hg : JointMono g)
    (hX : X.Flat) (hB : ∀ j, (B j).Flat) :
    JointMono (fun ij : ι × κ => f ij.1 ⊗ₕ g ij.2) := by
  refine of_eq_zero fun _ h => (hg.id_tens hX).eq_zero fun j =>
    (hf.tens_id (hB j)).eq_zero fun i => ?_
  have hh := h (i, j)
  rw [Hom.tens_gf] at hh
  exact hh

theorem tens [C.TensorFlat] (hf : JointMono f) (hg : JointMono g) :
    JointMono (fun ij : ι × κ => f ij.1 ⊗ₕ g ij.2) :=
  hf.tens_fg hg (fun _ => Obj.flat _) Y.flat

end JointMono

namespace JointEpi
variable {f : ∀ i, A i ⟶ₒ X} {g : ∀ j, B j ⟶ₒ Y}

theorem tens_id (hf : JointEpi f) (Y : C.Obj) :
    JointEpi (fun i => f i ⊗ₕ Y.id) :=
  hf.map Y.tensRight

theorem id_tens (hg : JointEpi g) (X : C.Obj) :
    JointEpi (fun j => X.id ⊗ₕ g j) :=
  hg.map X.tensLeft

theorem tens (hf : JointEpi f) (hg : JointEpi g) :
    JointEpi (fun ij : ι × κ => f ij.1 ⊗ₕ g ij.2) := by
  refine of_eq_zero fun _ h => (hg.id_tens X).eq_zero fun j =>
    (hf.tens_id (B j)).eq_zero fun i => ?_
  have hh := h (i, j)
  rw [Hom.tens_fg] at hh
  exact hh

end JointEpi

end OAI.NumberTheory.ShaFiniteness.Stage
