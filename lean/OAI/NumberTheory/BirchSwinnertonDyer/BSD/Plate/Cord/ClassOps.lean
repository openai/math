module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor

/-!
# Restriction, twisting and tensor on extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G H : Mesh} {A B X Y Z : Cord G}

/-! ## Restriction -/

section
variable (m : H.Map G)

def Edge.restrict : X.Edge Y →ₗ[ℚ] (X.restrict m).Edge (Y.restrict m) where
  toFun r {_ _} e := r (m.edge e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Edge.restrict_delta (f : ∀ v, X v →ₗ[ℚ] Y v) :
    Edge.restrict m (X.delta Y f) =
      (X.restrict m).delta (Y.restrict m) (fun v => f (m.vert v)) := rfl

/-- Restrict an extension class along a mesh map. -/
@[no_expose] def Ext.restrict : X.Ext Y →ₗ[ℚ] (X.restrict m).Ext (Y.restrict m) :=
  Ext.lift (Ext.mk _ _ ∘ₗ Edge.restrict m) (fun _ => by simp [Edge.restrict_delta])

theorem Ext.restrict_mk (r : X.Edge Y) :
    Ext.restrict m (Ext.mk X Y r) = Ext.mk (X.restrict m) (Y.restrict m) (Edge.restrict m r) :=
  Ext.lift_mk ..

theorem Hom.restrict_push {f} (hf : X.Hom Y f) (x : A.Ext X) :
    Ext.restrict m (hf.push x) = (hf.restrict m).push (Ext.restrict m x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.push_mk, Ext.restrict_mk, Ext.restrict_mk, Hom.push_mk]
  rfl

theorem Hom.restrict_pull {f} (hf : X.Hom Y f) (x : Y.Ext A) :
    Ext.restrict m (hf.pull x) = (hf.restrict m).pull (Ext.restrict m x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.pull_mk, Ext.restrict_mk, Ext.restrict_mk, Hom.pull_mk]
  rfl

theorem Seq.cls_restrict {i p} (h : X.Seq Y Z i p) :
    (h.restrict m).cls = Ext.restrict m h.cls := by
  rw [show h.cls = Ext.mk _ _ h.rep from rfl, Ext.restrict_mk, Seq.cls_iff]
  refine ⟨fun v => h.s (m.vert v), fun v => h.ps _, ?_⟩
  exact congrArg (Edge.restrict m) h.post_rep

end

/-! ## Twist -/

set_option backward.isDefEq.respectTransparency true in
theorem delta_twist (X Y : Cord G) (n) (f) :
    (X.twist n).delta (Y.twist n) f = X.delta Y f :=
  Edge.ext_fly fun _ _ => by
    rw [delta_fly, twist_fly, twist_fly, map_smul, map_smul, delta_fly, smul_sub]

namespace Ext

set_option backward.isDefEq.respectTransparency true in
private opaque twistData (X Y : Cord G) (n) :
    {e : X.Ext Y ≃ₗ[ℚ] (X.twist n).Ext (Y.twist n) //
      ∀ r, e (Ext.mk X Y r) = Ext.mk (X.twist n) (Y.twist n) r} := by
  let F : X.Ext Y →ₗ[ℚ] (X.twist n).Ext (Y.twist n) :=
    Ext.lift (Ext.mk (X.twist n) (Y.twist n)) (fun g => by rw [← delta_twist X Y n, mk_delta])
  have t r : F (Ext.mk X Y r) = Ext.mk (X.twist n) (Y.twist n) r := Ext.lift_mk ..
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩, t⟩
  · intro x y h
    obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
    obtain ⟨s,rfl⟩ := Ext.mk_surj _ _ y
    simp only [t, mk_eq, delta_twist] at h
    rw [mk_eq]
    exact h
  · intro y
    obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ y
    exact ⟨_,t r⟩

/-- Twist an extension class. -/
@[no_expose] def twist (n) : X.Ext Y ≃ₗ[ℚ] (X.twist n).Ext (Y.twist n) :=
  (twistData X Y n).1

theorem twist_mk (n) (r : X.Edge Y) :
    Ext.twist n (Ext.mk X Y r) = Ext.mk (X.twist n) (Y.twist n) r :=
  (twistData X Y n).2 r

theorem twist_symm_mk (n) (r : X.Edge Y) :
    (Ext.twist n).symm (Ext.mk (X.twist n) (Y.twist n) r) = Ext.mk X Y r :=
  (LinearEquiv.symm_apply_eq _).mpr (twist_mk n r).symm

end Ext

theorem Seq.cls_twist {i p} (h : X.Seq Y Z i p) (n) :
    (h.twist n).cls = Ext.twist n h.cls := by
  rw [show h.cls = Ext.mk _ _ h.rep from rfl, Ext.twist_mk, Seq.cls_iff]
  refine ⟨h.s, h.ps, ?_⟩
  rw [delta_twist]
  exact h.post_rep

theorem Hom.twist_push {f} (hf : X.Hom Y f) (n) (x : A.Ext X) :
    Ext.twist n (hf.push x) = (hf.twist n).push (Ext.twist n x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.push_mk, Ext.twist_mk, Ext.twist_mk, Hom.push_mk]
  rfl

theorem Hom.twist_pull {f} (hf : X.Hom Y f) (n) (x : Y.Ext A) :
    Ext.twist n (hf.pull x) = (hf.twist n).pull (Ext.twist n x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.pull_mk, Ext.twist_mk, Ext.twist_mk, Hom.pull_mk]
  rfl

def Over.pushEquiv {f} (hf : X.Over Y f) : A.Ext X ≃ₗ[ℚ] A.Ext Y where
  __ := hf.push
  invFun := hf.symm.push
  left_inv := hf.symm.push_push_id hf (by simp)
  right_inv := hf.push_push_id hf.symm (by simp)

def Over.pullEquiv {f} (hf : X.Over Y f) : Y.Ext A ≃ₗ[ℚ] X.Ext A where
  __ := hf.pull
  invFun := hf.symm.pull
  left_inv := hf.symm.pull_pull_id hf (by simp)
  right_inv := hf.pull_pull_id hf.symm (by simp)

theorem Over.pushEquiv_apply {f} (hf : X.Over Y f) (x : A.Ext X) :
    hf.pushEquiv x = hf.push x := rfl

theorem Over.pullEquiv_apply {f} (hf : X.Over Y f) (x : Y.Ext A) :
    hf.pullEquiv x = hf.pull x := rfl

/-- Retwist an extension of weight n. -/
def Ext.slide {n} (a b) (h : n + a = b) :
    X.Ext (Y.twist n) ≃ₗ[ℚ] (X.twist a).Ext (Y.twist b) :=
  (Ext.twist a).trans (over_twist_twist Y _ _ _ h).pushEquiv

set_option backward.isDefEq.respectTransparency true in
theorem Ext.slide_mk {n} (a b) (h : n + a = b) (r : X.Edge (Y.twist n)) :
    Ext.slide a b h (Ext.mk X (Y.twist n) r) = Ext.mk (X.twist a) (Y.twist b) r := by
  rw [Ext.slide, LinearEquiv.trans_apply, Ext.twist_mk, Over.pushEquiv_apply, Hom.push_mk]
  exact congrArg _ (Edge.ext fun _ _ => by simp [Edge.post_apply])

theorem Ext.slide_symm_mk {n} (a b) (h : n + a = b) (r : (X.twist a).Edge (Y.twist b)) :
    (Ext.slide a b h).symm (Ext.mk (X.twist a) (Y.twist b) r) = Ext.mk X (Y.twist n) r :=
  (LinearEquiv.symm_apply_eq _).mpr (slide_mk (X := X) (Y := Y) a b h r).symm

/-! ## Right tensor -/

theorem Edge.ext_pair {r s : (X.tensor Y).Edge Z}
    (h : ∀ {v w} (e : G.E v w) (x y), r e (pair ℂ x y) = s e (pair ℂ x y)) : r = s := by
  funext v w e
  exact pair_ext (h e)

section
set_option backward.isDefEq.respectTransparency true

def Edge.tensorRight (Z : Cord G) :
    X.Edge Y →ₗ[ℚ] (X.tensor Z).Edge (Y.tensor Z) where
  toFun r {_ w} e := boxMap (r e) (LinearMap.id : ℂ ⊗[ℚ] Z w →ₗ[ℂ] ℂ ⊗[ℚ] Z w)
  map_add' r s := by
    refine ext_pair (X := X) (Y := Z) (Z := Y.tensor Z) ?_
    intros; simp; rw [boxMap_pair, boxMap_pair, boxMap_pair]; simp
  map_smul' a r := by
    refine ext_pair (X := X) (Y := Z) (Z := Y.tensor Z) ?_
    intros; simp; rw [boxMap_pair, boxMap_pair]; simp [map_rat_smul]

theorem Edge.tensorRight_pair (Z : Cord G) (r : X.Edge Y)
    {v w} (e : G.E v w) (x y) :
    Edge.tensorRight Z r e (pair ℂ x y) = pair ℂ (r e x) y :=
  boxMap_pair _ LinearMap.id _ _

theorem Edge.tensorRight_delta (f : ∀ v, X v →ₗ[ℚ] Y v) (Z : Cord G) :
    Edge.tensorRight Z (X.delta Y f) =
      (X.tensor Z).delta (Y.tensor Z) (fun v => (f v).rTensor (Z v)) := by
  refine Edge.ext_pair fun e x y => ?_
  obtain ⟨x,rfl⟩ := (X.fly e).surjective x
  obtain ⟨y,rfl⟩ := (Z.fly e).surjective y
  rw [tensorRight_pair, delta_fly, ← tensor_fly, delta_fly, tensor_fly,
    rTensor_pair, rTensor_pair, tensor_fly]
  simp

theorem Edge.post_tensorRight (Y : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v) (Z : Cord G) (r : A.Edge X) :
    Edge.post (Y.tensor Z) (fun v => (f v).rTensor (Z v)) (Edge.tensorRight Z r) =
      Edge.tensorRight Z (Edge.post Y f r) :=
  Edge.ext_pair fun _ _ _ => by
    rw [post_apply, tensorRight_pair, tensorRight_pair, rTensor_pair, post_apply]

theorem Edge.pre_tensorRight (X : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v) (Z : Cord G) (r : Y.Edge A) :
    Edge.pre (X.tensor Z) (fun v => (f v).rTensor (Z v)) (Edge.tensorRight Z r) =
      Edge.tensorRight Z (Edge.pre X f r) :=
  Edge.ext_pair fun _ _ _ => by
    rw [pre_apply, rTensor_pair, tensorRight_pair, tensorRight_pair, pre_apply]

/-- Tensor an extension class on the right. -/
@[no_expose] def Ext.tensorRight (Z : Cord G) :
    X.Ext Y →ₗ[ℚ] (X.tensor Z).Ext (Y.tensor Z) :=
  Ext.lift (Ext.mk _ _ ∘ₗ Edge.tensorRight Z)
    (fun _ => by rw [LinearMap.comp_apply, Edge.tensorRight_delta, Ext.mk_delta])

theorem Ext.tensorRight_mk (Z : Cord G) (r : X.Edge Y) :
    Ext.tensorRight Z (Ext.mk X Y r) =
      Ext.mk (X.tensor Z) (Y.tensor Z) (Edge.tensorRight Z r) :=
  Ext.lift_mk ..

theorem Seq.cls_rTensor {i p} (h : X.Seq Y Z i p) (A : Cord G) :
    (h.rTensor A).cls = Ext.tensorRight A h.cls := by
  rw [show h.cls = Ext.mk _ _ h.rep from rfl, Ext.tensorRight_mk, Seq.cls_iff]
  refine ⟨fun v => (h.s v).rTensor (A v), ?_, ?_⟩
  · intro v z
    change Z v ⊗[ℚ] A v at z
    induction z with
    | add => simp [*]
    | tmul => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h.ps]
  · rw [Edge.post_tensorRight, post_rep, Edge.tensorRight_delta]

theorem Hom.tensorRight_push {f} (hf : X.Hom Y f) (Z : Cord G) (x : A.Ext X) :
    Ext.tensorRight Z (hf.push x) = (hf.rTensor Z).push (Ext.tensorRight Z x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.push_mk, Ext.tensorRight_mk, Ext.tensorRight_mk, Hom.push_mk, Edge.post_tensorRight]

theorem Hom.tensorRight_pull {f} (hf : X.Hom Y f) (Z : Cord G) (x : Y.Ext A) :
    Ext.tensorRight Z (hf.pull x) = (hf.rTensor Z).pull (Ext.tensorRight Z x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.pull_mk, Ext.tensorRight_mk, Ext.tensorRight_mk, Hom.pull_mk, Edge.pre_tensorRight]

theorem Hom.tensorRight_nat {f} (hf : A.Hom B f) (x : X.Ext Y) :
    (hf.lTensor Y).push (Ext.tensorRight A x) =
      (hf.lTensor X).pull (Ext.tensorRight B x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Ext.tensorRight_mk, Ext.tensorRight_mk, Hom.push_mk, Hom.pull_mk]
  exact congrArg _ (Edge.ext_pair fun _ _ _ => by
    rw [Edge.post_apply, Edge.pre_apply, Edge.tensorRight_pair, lTensor_pair, lTensor_pair,
      Edge.tensorRight_pair])

theorem Ext.tensorRight_assoc (x : X.Ext Y) (A B : Cord G) :
    (over_assoc Y A B).push (Ext.tensorRight B (Ext.tensorRight A x)) =
      (over_assoc X A B).pull (Ext.tensorRight (A.tensor B) x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [tensorRight_mk, tensorRight_mk, tensorRight_mk, Hom.push_mk, Hom.pull_mk]
  refine congrArg _ (Edge.ext_pair fun {v w} e u z => ?_)
  change ℂ ⊗[ℚ] (X w ⊗[ℚ] A w) at u
  induction u using induction_pair with
  | pair => rw [Edge.post_apply, Edge.pre_apply, Edge.tensorRight_pair,
      Edge.tensorRight_pair, assoc_pair, assoc_pair, Edge.tensorRight_pair]
  | add => simp [*]

theorem Ext.tensorRight_unit (x : X.Ext Y) :
    (over_rid Y).push (Ext.tensorRight (unit G) x) = (over_rid X).pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [tensorRight_mk, Hom.push_mk, Hom.pull_mk]
  exact congrArg _ (Edge.ext_pair fun _ _ _ => by
    rw [Edge.post_apply, Edge.pre_apply, Edge.tensorRight_pair, rid_pair, rid_pair, map_smul])

theorem Ext.tensorRight_tate (x : X.Ext Y) (n) :
    (over_tate_right Y n).push (Ext.tensorRight (tate G n) x) =
      (over_tate_right X n).pull (Ext.twist n x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [tensorRight_mk, Hom.push_mk, twist_mk, Hom.pull_mk]
  refine congrArg _ (Edge.ext_pair fun {v w} e x q => ?_)
  rw [Edge.post_apply, Edge.pre_apply, Edge.tensorRight_pair]
  change ℂ ⊗[ℚ] ℚ at q
  change (TensorProduct.rid ℚ (Y w)).toLinearMap.baseChange ℂ (pair ℂ (r e x) q) =
    r e ((TensorProduct.rid ℚ (X w)).toLinearMap.baseChange ℂ (pair ℂ x q))
  rw [rid_pair, rid_pair, map_smul]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
