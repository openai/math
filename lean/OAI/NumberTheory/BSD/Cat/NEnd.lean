module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import Mathlib.Data.Finset.NoncommProd
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.NAdd

/-!
# Endomorphisms acting on n-ary tensor products

No rank-tensor assumptions needed here. For the higher-level API identifying
this with the `Slot` action, see downstream.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {ι : Type*} (X : ι → C.Obj)

section
variable [Finite ι]

/-- Joint action. -/
def tensorEnd : (∀ i, (X i).End) →* (tensor X).End where
  toFun := Hom.tensor
  map_one' := tensor_id X
  map_mul' := Hom.tensor_comp

lemma tensorEnd_apply (f) : tensorEnd X f = Hom.tensor f := rfl

open Classical in
/-- Single-factor action. -/
def tensorOneEnd (i : ι) : (X i).End →+* (tensor X).End where
  __ := (tensorEnd X).comp (MonoidHom.mulSingle _ i)
  map_zero' := Hom.tensor_zero i (by simp)
  map_add' f g := Hom.tensor_update_add 1 i f g

lemma tensorOneEnd_apply [int : DecidableEq ι] (i : ι) (f : (X i).End) :
    tensorOneEnd X i f = Hom.tensor (Pi.mulSingle i f) := by
  rw [Subsingleton.elim int (Classical.typeDecidableEq ι)]
  rfl

lemma tensorEnd_mulSingle [DecidableEq ι] (i : ι) (f : (X i).End) :
    tensorEnd X (Pi.mulSingle i f) = tensorOneEnd X i f :=
  (tensorOneEnd_apply X i f).symm

lemma commute_tensorOneEnd {i j : ι} (h : i ≠ j) (f : (X i).End) (g : (X j).End) :
    Commute (tensorOneEnd X i f) (tensorOneEnd X j g) := by
  classical
  rw [← tensorEnd_mulSingle, ← tensorEnd_mulSingle]
  apply Commute.map
  exact Pi.mulSingle_commute (f := fun i => (X i).End) h f g

end

set_option backward.isDefEq.respectTransparency false in
lemma tensorEnd_prod [Fintype ι] (f : ∀ i, (X i).End) :
    tensorEnd X f = Finset.univ.noncommProd (fun i => tensorOneEnd X i (f i))
      (fun _ _ _ _ h => commute_tensorOneEnd X h _ _) := by
  classical
  conv => lhs; rw [← Finset.noncommProd_mulSingle f, Finset.map_noncommProd]
  exact Finset.noncommProd_congr rfl (fun i _ => tensorEnd_mulSingle X i (f i)) _

lemma tensorOneEnd_sq [Finite ι] {Y : ι → C.Obj} (i : ι)
    (g : ∀ j, X j ⟶ₒ Y j) {l : (X i).End} {r : (Y i).End}
    (h : Sq l r (g i) (g i)) :
    Sq (tensorOneEnd X i l) (tensorOneEnd Y i r) (Hom.tensor g) (Hom.tensor g) := by
  classical
  rw [tensorOneEnd_apply, tensorOneEnd_apply]
  apply Sq.tensor
  intro j
  rcases eq_or_ne j i with rfl|hne
  · simpa
  · rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hne]
    exact Sq.vid _

lemma tensorSplit_tensorOneEnd_sq [Finite ι] (i : ι) (f : (X i).End) :
    Sq (tensorSplit i X).hom (tensorSplit i X).hom
      (tensorOneEnd X i f) (f ⊗ₕ (tensor (fun j : {j // j ≠ i} => X j)).id) := by
  classical
  rw [tensorOneEnd_apply]
  have h := tensorSplit_sq (X := X) (X' := X) i (Pi.mulSingle i f)
  rw [Pi.mulSingle_eq_same] at h
  rw [show (fun j : {j // j ≠ i} => Pi.mulSingle (M := fun k => (X k).End) i f j) =
      fun j : {j // j ≠ i} => (X j).id from funext fun j => by
        rw [Pi.mulSingle_eq_of_ne j.property]; rfl,
    tensor_id] at h
  exact h

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
