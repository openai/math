module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.ClassOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth

/-!
# Tensoring on Betti

External product as an isomorphism of cords (`cross`).
Compatibility of raw edges with spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open scoped TensorProduct
open Function Cord

namespace CM

variable {A X Y Z : CR}

def tensorRight (f : X ⇒ᶜ Y) (Z : CR) : X.tensor Z ⇒ᶜ Y.tensor Z :=
  ⟨f.lin.rTensor Z.space, f.hom.rTensor Z⟩

lemma tensorRight_tmul (f : X ⇒ᶜ Y) (Z) (x z) :
    f.tensorRight Z (x ⊗ₜ[ℚ] z) = f x ⊗ₜ[ℚ] z := by
  exact LinearMap.rTensor_tmul ..

lemma tensorRight_push (f : X ⇒ᶜ Y) (Z) (x : A.Ext X) :
    Ext.tensorRight Z (f.push x) = (f.tensorRight Z).push (Ext.tensorRight Z x) :=
  f.hom.tensorRight_push ..

lemma tensor_ext {f g : X.tensor Y ⇒ᶜ Z}
    (h : ∀ x y, f (x ⊗ₜ[ℚ] y) = g (x ⊗ₜ[ℚ] y)) : f = g := by
  ext z
  change X.space ⊗[ℚ] Y.space at z
  induction z with
  | tmul => exact h _ _
  | add _ _ p q => rw [map_add,map_add,p,q]

lemma pull_inj {f : X ⇒ᶜ Y} (h : Bijective f) : Injective (f.pull (Z := Z)) := by
  obtain ⟨g,k,-⟩ := inv_exists h
  exact LeftInverse.injective (g := g.pull) fun x => by rw [pull_pull,k,id_pull]

lemma push_inj {f : X ⇒ᶜ Y} (h : Bijective f) : Injective (f.push (Z := Z)) :=
  (sect_bij h).push

lemma Sequence.tensorRight {i : X ⇒ᶜ Y} {p : Y ⇒ᶜ Z} (s : Sequence i p) (A : CR) :
    Sequence (i.tensorRight A) (p.tensorRight A) :=
  s.rTensor A

lemma Sequence.tensorRight_cls {i : X ⇒ᶜ Y} {p : Y ⇒ᶜ Z} (s : Sequence i p) (A : CR) :
    (s.tensorRight A).cls = Ext.tensorRight A s.cls :=
  s.cls_rTensor A

end CM

variable {X Y Z W : Obj}

lemma cross_hom (X Y : Obj) :
    (H X).PairQ (H Y) (H (X.tensor Y)) (X.bqCross Y).overQ :=
  X.cord_ptCup Y placeQ

def cross (X Y : Obj) : (H X).tensor (H Y) ⇒ᶜ H (X.tensor Y) :=
  ⟨TensorProduct.lift (X.bqCross Y).overQ,(cross_hom X Y).lift⟩

lemma cross_tmul (X Y : Obj) (x y) : cross X Y (x ⊗ₜ[ℚ] y) = X.bqCross Y x y := by
  exact TensorProduct.lift.tmul ..

lemma cross_bij (X Y : Obj) : Bijective (cross X Y) := by
  exact X.ptCup_bijective Y archQ ℚ

lemma cross_ext {A : CR} {f g : H (X.tensor Y) ⇒ᶜ A}
    (h : ∀ x y, f (X.bqCross Y x y) = g (X.bqCross Y x y)) : f = g := by
  have e : f ⊚ cross X Y = g ⊚ cross X Y :=
    CM.tensor_ext (fun x y => by rw [CM.comp_apply,CM.comp_apply,cross_tmul,h])
  ext z
  obtain ⟨z,rfl⟩ := (cross_bij X Y).2 z
  exact DFunLike.congr_fun e z

namespace CM

private lemma right_exists (f : H X ⇒ᶜ H Y) (Z : Obj) :
    ∃ g, g ⊚ cross X Z = cross Y Z ⊚ f.tensorRight (H Z) := by
  obtain ⟨u,-,e⟩ := inv_exists (cross_bij X Z)
  refine ⟨(cross Y Z ⊚ f.tensorRight (H Z)) ⊚ u,?_⟩
  rw [assoc,e,comp_id]

@[no_expose] def right (f : H X ⇒ᶜ H Y) (Z : Obj) :
    H (X.tensor Z) ⇒ᶜ H (Y.tensor Z) :=
  (right_exists f Z).choose

lemma right_nat (f : H X ⇒ᶜ H Y) (Z) :
    f.right Z ⊚ cross X Z = cross Y Z ⊚ f.tensorRight (H Z) :=
  (right_exists f Z).choose_spec

lemma right_cross (f : H X ⇒ᶜ H Y) (Z) (x z) :
    f.right Z (X.bqCross Z x z) = Y.bqCross Z (f x) z := by
  rw [← cross_tmul, ← comp_apply, right_nat,comp_apply,tensorRight_tmul,cross_tmul]

@[simp] lemma id_right (X Z : Obj) : (id (H X)).right Z = id _ :=
  cross_ext fun _ _ => right_cross ..

lemma comp_right (g : H Y ⇒ᶜ H Z) (f : H X ⇒ᶜ H Y) (W) :
    (g ⊚ f).right W = g.right W ⊚ f.right W :=
  cross_ext fun _ _ => by simp [right_cross]

lemma add_right (f g : H X ⇒ᶜ H Y) (Z) :
    (f+g).right Z = f.right Z + g.right Z :=
  cross_ext fun _ _ => by simp [right_cross]

@[simp] lemma zero_right (Z : Obj) : (0 : H X ⇒ᶜ H Y).right Z = 0 :=
  cross_ext fun _ _ => by simp [right_cross]

lemma Sect.right {f : H X ⇒ᶜ H Y} (hf : f.Sect) (Z : Obj) : (f.right Z).Sect := by
  obtain ⟨a,e⟩ := hf
  exact ⟨a.right Z,by rw [← comp_right,e,id_right]⟩

lemma Back.right {f : H X ⇒ᶜ H Y} {g : H Y ⇒ᶜ H Z}
    (h : Back f g) (W : Obj) : Back (f.right W) (g.right W) := by
  obtain ⟨a,b,d,e,k⟩ := h.contracting
  apply Back.of_contracting (a := a.right W) (b := b.right W)
  · rw [← comp_right,h.zero,zero_right]
  · rw [← comp_right,d,id_right]
  · rw [← comp_right, ← comp_right, ← add_right,e,id_right]
  · rw [← comp_right,k,id_right]

end CM

namespace Raw

lemma b_right {i} (f : X.Hom Y i) (Z) :
    b (f.tensorRight Z) = (b f).right Z := by
  apply cross_ext
  intro x z
  rw [CM.right_cross,b_apply,b_apply]
  exact Dia.tensorRight_bqCross ..

lemma edge_right_tensor {f : X ⟶ᵈ Y} (h : b f = 0) (Z) :
    (cross X Z).push (Ext.tensorRight (H Z) (edge f)) =
    (cross Y Z).pull (edge (f.tensorRight Z)) := by
  have hr : b (f.tensorRight Z) = 0 := by rw [b_right,h,CM.zero_right]
  rw [edge_eq h,edge_eq hr, ← CM.Sequence.tensorRight_cls]
  apply CM.Sequence.square _ _ _ (b (f.rightCone Z).hom ⊚ cross f.cone Z)
  · rw [CM.assoc,← CM.right_nat, ← b_right, ← CM.assoc, ← b_pre,
        Dia.Hom.rightCone_π]
  · rw [← CM.assoc, ← b_post, Dia.Hom.rightCone_ι,b_right,CM.right_nat]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Raw
