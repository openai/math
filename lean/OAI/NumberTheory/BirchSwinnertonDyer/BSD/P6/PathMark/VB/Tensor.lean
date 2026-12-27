module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Binary

/-! # Tensor product -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function
namespace BSD.P6.PathMark

namespace VB
open CategoryTheory Limits
variable {X Y Z : QP ℚ} {E F G : VB X}


open scoped TensorProduct

abbrev TFiber (E F : VB X) (x : X.space.All) := E.fiber x ⊗[ℂ] F.fiber x

def simple (v : E.Raw) (w : F.Raw) (x : X.space.All) : TFiber E F x := v x ⊗ₜ w x

inductive Simple (E F : VB X) (x : X.space.All) : (∀ y, TFiber E F y) → Prop where
  | tmul {v : E.Raw} {w : F.Raw} : E.Valid v x → F.Valid w x → Simple E F x (simple v w)
  | cong {v w} : Simple E F x v → (∀ᶠ y in 𝓝 x, v y = w y) → Simple E F x w
  | add {v w} : Simple E F x v → Simple E F x w → Simple E F x (v+w)

variable {x : X.space.All} {v : ∀ y, TFiber E F y}

theorem Simple.smul {r} (hr : AlgAt r x) (hv : Simple E F x v) : Simple E F x (r • v) := by
  induction hv with
  | tmul h k =>
    exact (tmul h (F.fabric.smul hr k)).cong (.of_forall fun _ => TensorProduct.tmul_smul ..)
  | cong _ e ih => exact ih.cong (e.mono fun y h => congrArg (r y • ·) h)
  | add _ _ ih ik => rw [smul_add]; exact ih.add ik

theorem Simple.pull (u : Y ⟶ X) {y} (hv : Simple E F (u.hom.allApp y) v) :
    Simple (E.pull u) (F.pull u) y (fun z => v (u.hom.allApp z)) := by
  induction hv with
  | tmul h k => exact tmul (E.valid_rebase u h) (F.valid_rebase u k)
  | cong _ e ih => exact ih.cong ((u.hom.continuous_allApp.tendsto y).eventually e)
  | add _ _ ih ik => exact ih.add ik

@[instance_reducible]
def tenRule (E F : VB X) : Rule X (TFiber E F) where
  Valid v x := Simple E F x v
  event h := by
    induction h with
    | tmul h k =>
      exact ((E.fabric.event h).and (F.fabric.event k)).mono fun _ p => .tmul p.1 p.2
    | cong _ e ih =>
      exact (ih.and e.eventually_nhds).mono fun _ p => p.1.cong p.2
    | add _ _ ih ik => exact (ih.and ik).mono fun _ p => p.1.add p.2
  cong := Simple.cong
  zero x := (Simple.tmul (E.fabric.zero x) (F.fabric.zero x)).cong
    (.of_forall fun _ => TensorProduct.tmul_zero ..)
  add := Simple.add
  smul := Simple.smul

theorem ribbonAt_tensor {I J : Type} [Fintype I] [Fintype J]
    {v : I → E.Raw} {w : J → F.Raw}
    (h : E.fabric.RibbonAt v x) (k : F.fabric.RibbonAt w x) :
    (tenRule E F).fabric.RibbonAt (fun p : I × J => simple (v p.1) (w p.2)) x := by
  refine Fabric.ribbonBasis ⟨fun p => Simple.tmul (h.valid _) (k.valid _), ?_⟩
    (h.basis.tensorProduct k.basis) ?_
  · intro s hs
    change Simple E F x s at hs
    induction hs with
    | tmul hi kj =>
      obtain ⟨a, ha, ea⟩ := h.spans hi
      obtain ⟨b, hb, eb⟩ := k.spans kj
      refine ⟨fun p => a p.1 * b p.2, fun p => (ha _).mul (hb _), ?_⟩
      filter_upwards [ea,eb] with y ey fy
      rw [simple, ← ey, ← fy, Fintype.sum_prod_type, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((a i y) * (b j y)) • (v i y ⊗ₜ w j y) = _
      rw [mul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    | cong _ e ih =>
      obtain ⟨a,ha,ea⟩ := ih
      exact ⟨a,ha,(ea.and e).mono fun _ p => p.1.trans p.2⟩
    | add _ _ ih ik =>
      obtain ⟨a,ha,ea⟩ := ih
      obtain ⟨b,hb,eb⟩ := ik
      refine ⟨a+b,fun p => (ha p).add (hb p),?_⟩
      filter_upwards [ea,eb] with y ey fy
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib,ey,fy]
  · rintro ⟨i,j⟩
    erw [Module.Basis.tensorProduct_apply, h.basis_apply, k.basis_apply]
    rfl

theorem ribbon_tensor (E F : VB X) : (tenRule E F).fabric.Ribbon := by
  intro x
  obtain ⟨I,_,v,h⟩ := E.ribbon x
  obtain ⟨J,_,w,k⟩ := F.ribbon x
  exact ⟨I × J,inferInstance,_,(h.and k).mono fun _ p => ribbonAt_tensor p.1 p.2⟩

@[instance_reducible]
def tensor (E F : VB X) : VB X where
  fiber := TFiber E F
  rule u := tenRule (E.pull u) (F.pull u)
  ribbon_rule _ := ribbon_tensor _ _
  change_rule u v := by exact fun h => Simple.pull (E := E.pull u) (F := F.pull u) v h

theorem pull_tensor (E F : VB X) (u : Y ⟶ X) :
    (tensor E F).pull u = tensor (E.pull u) (F.pull u) := rfl

theorem valid_tensor : (tensor E F).Valid v x ↔ Simple E F x v := Iff.rfl

theorem valid_simple {a : E.Raw} {b : F.Raw} (ha : E.Valid a x) (hb : F.Valid b x) :
    (tensor E F).Valid (simple a b) x := valid_tensor.mpr (.tmul ha hb)

@[simp] theorem rank_tensor (E F : VB X) (x) :
    (tensor E F).rank x = E.rank x * F.rank x :=
  Module.finrank_tensorProduct ..

theorem Rank.tensor {r s} (h : E.Rank r) (k : F.Rank s) : (E.tensor F).Rank (r*s) :=
  fun _ => by rw [rank_tensor, h, k]

/-- Defining a map out of a tensor bundle: test on raw simple tensors. -/
def tensorLift
    (f : ∀ x, E.fiber x ⊗[ℂ] F.fiber x →ₗ[ℂ] G.fiber x)
    (hf : ∀ {x a b}, E.Valid a x → F.Valid b x →
      G.Valid (fun y => f y (a y ⊗ₜ b y)) x) : tensor E F ⟶ G where
  atPt := f
  valid' {v x} h := by
    rw [valid_tensor] at h
    induction h with
    | tmul h k => exact hf h k
    | cong _ e ih => exact G.fabric.cong ih (e.mono fun _ p => congrArg _ p)
    | add _ _ ih ik =>
      exact G.fabric.cong (G.fabric.add ih ik) (.of_forall fun y => (map_add (f y) ..).symm)

/-- Same induction with arbitrary predicate closed under + and congruence.
Use this for iterated tensors. -/
theorem tensor_induction
    {P : (tensor E F).Raw → Prop}
    (tmul : ∀ {a b}, E.Valid a x → F.Valid b x → P (simple a b))
    (cong : ∀ {v w}, P v → (∀ᶠ y in 𝓝 x, v y = w y) → P w)
    (add : ∀ {v w}, P v → P w → P (v+w))
    (h : (tensor E F).Valid v x) : P v := by
  rw [valid_tensor] at h
  induction h with
  | tmul h k => exact tmul h k
  | cong _ e ih => exact cong ih e
  | add _ _ ih ik => exact add ih ik

theorem tensor_ext {f g : tensor E F ⟶ G}
    (h : ∀ x (a : E.fiber x) (b : F.fiber x),
      f.atPt x (a ⊗ₜ b) = g.atPt x (a ⊗ₜ b)) :
    f = g := by
  apply hom_ext
  intro x v
  change E.fiber x ⊗[ℂ] F.fiber x at v
  induction v with
  | tmul a b => exact h x a b
  | add v w hv hw => rw [map_add,map_add,hv,hw]

variable {E' F' : VB X}

def Hom.tensor (f : E ⟶ E') (g : F ⟶ F') : E.tensor F ⟶ E'.tensor F' :=
  tensorLift (fun x => TensorProduct.map (f.atPt x) (g.atPt x))
    (fun ha hb => valid_simple (f.valid ha) (g.valid hb))

theorem tensor_atPt (f : E ⟶ E') (g : F ⟶ F') (x) :
    (f.tensor g).atPt x = TensorProduct.map (f.atPt x) (g.atPt x) := rfl

@[instance_reducible]
def tensorF (X) : VB X × VB X ⥤ VB X where
  obj p := tensor p.1 p.2
  map f := f.1.tensor f.2
  map_id _ := tensor_ext fun _ _ _ => rfl
  map_comp _ _ := tensor_ext fun _ _ _ => rfl

def tensorIso (e : E ≅ E') (f : F ≅ F') : E.tensor F ≅ E'.tensor F' :=
  (tensorF X).mapIso (e.prod f)

/-- Define an iso by a map whose fibers are bijective.
Uses pointwise inverse for strict pull compatibility. -/
def isoOfBijective (f : E ⟶ F) (h : ∀ x, Bijective (f.atPt x)) : E ≅ F where
  hom := f
  inv := {
    atPt x := (LinearEquiv.ofBijective (f.atPt x) (h x)).symm.toLinearMap
    valid' {v x} hv := by
      let := isIso_of_bijective h
      refine E.fabric.cong ((inv f).valid hv) (.of_forall fun y => (h y).1 ?_)
      exact (congrArg (fun g => Hom.atPt g y (v y)) (IsIso.inv_hom_id f)).trans
        ((LinearEquiv.ofBijective (f.atPt y) (h y)).apply_symm_apply (v y)).symm }
  hom_inv_id := hom_ext fun x v => (LinearEquiv.ofBijective _ (h x)).symm_apply_apply v
  inv_hom_id := hom_ext fun x v => (LinearEquiv.ofBijective _ (h x)).apply_symm_apply v

def comm (E F : VB X) : E.tensor F ≅ F.tensor E :=
  isoOfBijective
    (tensorLift (fun _ => (TensorProduct.comm ℂ _ _).toLinearMap)
      (fun h k => valid_simple k h))
    (fun _ => (TensorProduct.comm ℂ _ _).bijective)

def leftUnit (E : VB X) : (one X).tensor E ≅ E :=
  isoOfBijective
    (tensorLift (fun _ => (TensorProduct.lid ℂ _).toLinearMap)
      (fun h k => E.fabric.smul (valid_one.mp h) k))
    (fun _ => (TensorProduct.lid ℂ _).bijective)

def rightUnit (E : VB X) : E.tensor (one X) ≅ E :=
  comm .. ≪≫ leftUnit E

theorem comm_naturality (f : E ⟶ E') (g : F ⟶ F') :
    f.tensor g ≫ (comm E' F').hom = (comm E F).hom ≫ g.tensor f :=
  tensor_ext fun _ _ _ => rfl

theorem leftUnit_naturality (f : E ⟶ E') :
    (𝟙 (one X) : _ ⟶ _).tensor f ≫ (leftUnit E').hom =
      (leftUnit E).hom ≫ f :=
  tensor_ext fun x a b => (map_smul (f.atPt x) (show ℂ from a) b).symm

def assoc (E F G : VB X) : (E.tensor F).tensor G ≅ E.tensor (F.tensor G) :=
  isoOfBijective
    (tensorLift (fun _ => (TensorProduct.assoc ℂ _ _ _).toLinearMap) (by
      let H := E.tensor (F.tensor G)
      intro x a b h k
      rw [valid_tensor] at h
      induction h with
      | tmul ha hb => exact valid_simple ha (valid_simple hb k)
      | cong _ e ih =>
        exact H.fabric.cong ih
          (e.mono fun _ he => by rw [he])
      | add _ _ ih ik =>
        exact H.fabric.cong (H.fabric.add ih ik)
          (.of_forall fun _ => by rw [Pi.add_apply, Pi.add_apply, TensorProduct.add_tmul, map_add])))
    (fun _ => (TensorProduct.assoc ℂ _ _ _).bijective)

theorem assoc_naturality {G' : VB X} (f : E ⟶ E') (g : F ⟶ F') (h : G ⟶ G') :
    (f.tensor g).tensor h ≫ (assoc E' F' G').hom = (assoc E F G).hom ≫ f.tensor (g.tensor h) := by
  refine tensor_ext fun x a b => ?_
  change E.fiber x ⊗[ℂ] F.fiber x at a
  induction a with
  | tmul => rfl
  | add _ _ ih ik => rw [TensorProduct.add_tmul, map_add, map_add, ih, ik]

@[instance_reducible] def leftTensor (T : VB X) : VB X ⥤ VB X :=
  (Functor.curry.obj (tensorF X)).obj T

@[instance_reducible] def rightTensor (T : VB X) : VB X ⥤ VB X :=
  (Functor.curry.obj (tensorF X)).flip.obj T

instance (T : VB X) : (leftTensor T).Additive :=
  ⟨tensor_ext fun _ _ _ => TensorProduct.tmul_add ..⟩

instance (T : VB X) : (rightTensor T).Additive :=
  ⟨tensor_ext fun _ _ _ => TensorProduct.add_tmul ..⟩

variable {i : E ⟶ F} {p : F ⟶ G}

theorem Short.tensor_left (h : Short i p) (T : VB X) :
    Short ((leftTensor T).map i) ((leftTensor T).map p) where
  inj x := Module.Flat.lTensor_preserves_injective_linearMap _ (h.inj x)
  surj x := LinearMap.lTensor_surjective _ (h.surj x)
  exact x := Module.Flat.lTensor_exact _ (h.exact x)

theorem Short.tensor_right (h : Short i p) (T : VB X) :
    Short ((rightTensor T).map i) ((rightTensor T).map p) where
  inj x := Module.Flat.rTensor_preserves_injective_linearMap _ (h.inj x)
  surj x := LinearMap.rTensor_surjective _ (h.surj x)
  exact x := Module.Flat.rTensor_exact _ (h.exact x)

def commNat (E : VB X) : leftTensor E ≅ rightTensor E :=
  NatIso.ofComponents (comm E) (fun f => comm_naturality _ f)

def leftUnitNat (X) : leftTensor (one X) ≅ 𝟭 (VB X) :=
  NatIso.ofComponents leftUnit (fun f => leftUnit_naturality f)

def rightUnitNat (X) : rightTensor (one X) ≅ 𝟭 (VB X) :=
  NatIso.ofComponents rightUnit (fun f => tensor_ext fun x a b =>
    (map_smul (f.atPt x) (show ℂ from b) a).symm)

theorem assoc_pull (u : Y ⟶ X) :
    pullIso (assoc E F G) u = assoc (E.pull u) (F.pull u) (G.pull u) := rfl

theorem comm_pull (u : Y ⟶ X) :
    pullIso (comm E F) u = comm (E.pull u) (F.pull u) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
