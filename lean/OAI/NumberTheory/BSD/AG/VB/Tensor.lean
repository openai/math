module
public import OAI.NumberTheory.BSD.AG.Nary.Permute
public import OAI.NumberTheory.BSD.AG.VB.TensorDefs
public import OAI.NumberTheory.BSD.AG.VB.Triv
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Binary tensor products

* `tmul` on fibers; comparison `tensorFiber` to ordinary tensor product
  (mathlib side domain).
* `tmulRaw`, `tmulΓ`.
* Isomorphisms via permutations. Strictly preserved by pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB

open scoped Matrix Kronecker TensorProduct

/-! ## Pure tensors -/

section
variable {m n m' n' : Type*} {R : Type*} [CommRing R]

def outer : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  .mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..)
    (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..)
    (fun _ _ _ => funext fun _ => mul_left_comm ..)

theorem outer_apply (x : m → R) (y : n → R) (i) :
    outer x y i = x i.1 * y i.2 := rfl

/-- Naturality of vector Kronecker product. -/
theorem kronecker_mulVec_outer [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ outer x y = outer (A *ᵥ x) (B *ᵥ y) := by
  funext i
  simp_rw [outer_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_mul_mul_comm _ _ _ _

variable [Fintype m] [DecidableEq m]

def outerEquiv : ((m → R) ⊗[R] (n → R)) ≃ₗ[R] (m × n → R) :=
  TensorProduct.comm .. ≪≫ₗ TensorProduct.piScalarRight .. ≪≫ₗ
    (LinearEquiv.curry ..).symm

theorem outerEquiv_tmul (x : m → R) (y : n → R) :
    outerEquiv (x ⊗ₜ[R] y) = outer x y := rfl

end

variable {X Y : Space}
variable {E F G H E' F' G' H' : VB X} {p : Point X}

section
variable (E F p)

def tmul : E.Fiber p →ₗ[p.R] F.Fiber p →ₗ[p.R] (E.tensor F).Fiber p := outer

theorem tmul_apply (x y i) : tmul E F p x y i = x i.1 * y i.2 := rfl

def tensorFiber : E.Fiber p ⊗[p.R] F.Fiber p ≃ₗ[p.R] (E.tensor F).Fiber p :=
  outerEquiv

@[simp] theorem tensorFiber_tmul (x y) :
    tensorFiber E F p (x ⊗ₜ[p.R] y) = tmul E F p x y :=
  outerEquiv_tmul _ _

@[simp] theorem tensorFiber_symm_tmul (x y) :
    (tensorFiber E F p).symm (tmul E F p x y) = x ⊗ₜ[p.R] y :=
  (tensorFiber E F p).symm_apply_eq.mpr (tensorFiber_tmul ..).symm

set_option backward.isDefEq.respectTransparency false in
@[elab_as_elim] theorem tensor_induction {motive : (E.tensor F).Fiber p → Prop}
    (z : (E.tensor F).Fiber p) (tmul : ∀ x y, motive (tmul E F p x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  obtain ⟨z, rfl⟩ := (tensorFiber E F p).surjective z
  induction z with
  | tmul x y => rw [tensorFiber_tmul]; exact tmul x y
  | add _ _ h k => rw [map_add]; exact add _ _ h k

theorem tensor_ext {M : Type*} [AddCommMonoid M] [Module p.R M]
    {f g : (E.tensor F).Fiber p →ₗ[p.R] M}
    (h : ∀ x y, f (tmul E F p x y) = g (tmul E F p x y)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using tensor_induction E F p with
  | tmul x y => exact h x y
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

end

theorem Hom.ext_tmul {f g : E.tensor F ⟶ᵥ G}
    (h : ∀ q x y, f.fiber q (tmul E F q x y) = g.fiber q (tmul E F q x y)) : f = g :=
  Hom.ext fun q => tensor_ext E F q (h q)

@[simp] theorem Hom.tensor_tmul (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (x y) :
    (f.tensor g).fiber p (tmul E F p x y) =
      tmul E' F' p (f.fiber p x) (g.fiber p y) := by
  rw [tensor_fiber, Matrix.toLin'_apply, tmul, kronecker_mulVec_outer,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem Hom.tensor_tensorFiber (f : E ⟶ᵥ E') (g : F ⟶ᵥ F')
    (z : E.Fiber p ⊗[p.R] F.Fiber p) :
    (f.tensor g).fiber p (tensorFiber E F p z) =
    tensorFiber E' F' p (TensorProduct.map (f.fiber p) (g.fiber p) z) := by
  induction z with
  | tmul => simp
  | add _ _ ih ih' => simp only [map_add, ih, ih']

@[simp] theorem Iso.tensor_tmul (f : E ≃ᵥ E') (g : F ≃ᵥ F') (x y) :
    (f.tensor g).fiber p (tmul E F p x y) =
      tmul E' F' p (f.fiber p x) (g.fiber p y) :=
  f.hom.tensor_tmul g.hom x y

section
variable (E F)

def tmulRaw : E.Raw →ₗ[Val X] F.Raw →ₗ[Val X] (E.tensor F).Raw := outer

theorem tmulRaw_apply (s t i) : tmulRaw E F s t i = s i.1 * t i.2 := rfl

@[simp] theorem evalRaw_tmulRaw (s t) :
    evalRaw p (tmulRaw E F s t) = tmul E F p (evalRaw p s) (evalRaw p t) := rfl

theorem pullRaw_tmulRaw (k : AG.Hom Y X) (s t) :
    pullRaw k (tmulRaw E F s t) =
    tmulRaw (E.pull k) (F.pull k) (pullRaw k s) (pullRaw k t) := rfl

theorem coords_tmulRaw (s t) :
    (E.tensor F).coords p (tmulRaw E F s t) =
      tmulRaw E F (E.coords p s) (F.coords p t) :=
  kronecker_mulVec_outer ((E.frame p)⁻¹).val ((F.frame p)⁻¹).val s t

theorem tensor_vec (i) :
    (E.tensor F).vec p i = tmulRaw E F (E.vec p i.1) (F.vec p i.2) := rfl

end

theorem RegAt.tmul {s t} (hs : E.RegAt p s) (ht : F.RegAt p t) :
    (E.tensor F).RegAt p (tmulRaw E F s t) := by
  rw [regAt_iff_coords, coords_tmulRaw]
  exact fun i => (hs i.1).mul (ht i.2)

theorem Section.tmul {s t} (hs : E.Section s) (ht : F.Section t) :
    (E.tensor F).Section (tmulRaw E F s t) :=
  fun p => (hs p).tmul (ht p)

@[simp] theorem Hom.tensor_act_tmulRaw (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (s t) :
    (f.tensor g).act (tmulRaw E F s t) =
      tmulRaw E' F' (f.act s) (g.act t) :=
  raw_ext fun _ => by simp

def tmulΓ (E F : VB X) : E.Γ →ₗ[O X] F.Γ →ₗ[O X] (E.tensor F).Γ :=
  .mk₂ (O X)
    (fun s t => ⟨tmulRaw E F s.val t.val, s.isSection.tmul t.isSection⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => add_mul ..))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_assoc ..))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_add ..))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_left_comm ..))

@[simp] theorem tmulΓ_val (s : E.Γ) (t : F.Γ) :
    (tmulΓ E F s t).val = tmulRaw E F s.val t.val := rfl

@[simp] theorem eval_tmulΓ (s : E.Γ) (t : F.Γ) :
    (E.tensor F).eval p (tmulΓ E F s t) = tmul E F p (E.eval p s) (F.eval p t) := rfl

theorem Γpull_tmulΓ (k : AG.Hom Y X) (s : E.Γ) (t : F.Γ) :
    (E.tensor F).Γpull k (tmulΓ E F s t) =
      tmulΓ (E.pull k) (F.pull k) (E.Γpull k s) (F.Γpull k t) := rfl

@[simp] theorem Hom.tensor_Γ_tmulΓ (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (s t) :
    (f.tensor g).Γ (tmulΓ E F s t) =
      tmulΓ E' F' (f.Γ s) (g.Γ t) :=
  Γ_ext fun _ => by simp

theorem isMatAt_tensor_iff (f : (E.tensor F).RawLin G) :
    IsMatAt (E.tensor F) G p (matrix f) ↔
    ∀ s t, E.RegAt p s → F.RegAt p t → G.RegAt p (rawAct f (tmulRaw E F s t)) := by
  simp only [rawAct_eq f]
  refine ⟨fun h _ _ hs ht => h.mulVec (hs.tmul ht),
    fun h => isMatAt_of_vec fun i => ?_⟩
  rw [tensor_vec]
  exact h _ _ (E.regAt_vec p i.1) (F.regAt_vec p i.2)

/-! ## Regular bilinear families -/

section
variable (E F G)

/-- A family of bilinear maps at all points. -/
abbrev RawBil := ∀ p, E.Fiber p →ₗ[p.R] F.Fiber p →ₗ[p.R] G.Fiber p

variable {E F G}

/-- Action of a bilinear family on sections. -/
def bilAct (b : RawBil E F G) (s : E.Raw) (t : F.Raw) : G.Raw :=
  pack fun p => b p (evalRaw p s) (evalRaw p t)

@[simp] theorem evalRaw_bilAct (b : RawBil E F G) (s t) :
    evalRaw p (bilAct b s t) = b p (evalRaw p s) (evalRaw p t) := rfl

def bilLift (b : RawBil E F G) : (E.tensor F).RawLin G :=
  fun p => (TensorProduct.lift (b p)).comp (tensorFiber E F p).symm.toLinearMap

@[simp] theorem bilLift_tmul (b : RawBil E F G) (x y) :
    bilLift b p (tmul E F p x y) = b p x y := by simp [bilLift]

theorem rawAct_bilLift (b : RawBil E F G) (s t) :
    rawAct (bilLift b) (tmulRaw E F s t) = bilAct b s t :=
  raw_ext fun p => by simp

/-- Construct from bilinear family preserving regularity. -/
def Hom.ofBil (b : RawBil E F G)
    (h : ∀ p s t, E.RegAt p s → F.RegAt p t → G.RegAt p (bilAct b s t)) :
    E.tensor F ⟶ᵥ G where
  fiber := bilLift b
  regular p := by
    rw [isMatAt_tensor_iff]
    simpa only [rawAct_bilLift] using h p

@[simp] theorem Hom.ofBil_tmul (b : RawBil E F G) (h) (x y) :
    (ofBil b h).fiber p (tmul E F p x y) = b p x y :=
  bilLift_tmul b x y

end

/-! ## Coherence -/

section
variable (E F G)

def tensorAssocPerm : FramePerm ((E.tensor F).tensor G) (E.tensor (F.tensor G)) where
  e := Equiv.prodAssoc ..
  frame _ _ _ := (mul_assoc ..).symm

def tensorAssoc : (E.tensor F).tensor G ≃ᵥ E.tensor (F.tensor G) :=
  (tensorAssocPerm E F G).iso

@[simp] theorem tensorAssoc_tmul (x y z) :
    (tensorAssoc E F G).hom.fiber p (tmul _ _ p (tmul E F p x y) z) =
    tmul _ _ p x (tmul F G p y z) :=
  funext fun _ => mul_assoc ..

@[simp] theorem tensorAssoc_inv_tmul (x y z) :
    (tensorAssoc E F G).inv.fiber p (tmul _ _ p x (tmul F G p y z)) =
    tmul _ _ p (tmul E F p x y) z :=
  funext fun _ => (mul_assoc ..).symm

theorem tensorAssoc_pull (k : AG.Hom Y X) :
    (tensorAssoc E F G).pull k = tensorAssoc (E.pull k) (F.pull k) (G.pull k) := rfl

variable {E F G}

theorem tensorAssoc_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (h : G ⟶ᵥ G') :
    (tensorAssoc E' F' G').hom.comp ((f.tensor g).tensor h) =
      (f.tensor (g.tensor h)).comp (tensorAssoc E F G).hom := by
  apply FramePerm.square
  intro i j
  simp only [Hom.tensor_mat]
  exact (mul_assoc ..).symm

end

section
variable (E F)

def tensorCommPerm : FramePerm (E.tensor F) (F.tensor E) where
  e := Equiv.prodComm ..
  frame _ _ _ := mul_comm ..

def tensorComm : E.tensor F ≃ᵥ F.tensor E := (tensorCommPerm E F).iso

theorem tensorComm_symm : (tensorComm E F).symm = tensorComm F E := rfl

theorem tensorComm_inv : (tensorComm E F).inv = (tensorComm F E).hom := rfl

@[simp] theorem tensorComm_tmul (x y) :
    (tensorComm E F).hom.fiber p (tmul E F p x y) = tmul F E p y x :=
  funext fun _ => mul_comm ..

theorem tensorComm_pull (k : AG.Hom Y X) :
    (tensorComm E F).pull k = tensorComm (E.pull k) (F.pull k) := rfl

variable {E F}

theorem tensorComm_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (tensorComm E' F').hom.comp (f.tensor g) =
      (g.tensor f).comp (tensorComm E F).hom := by
  apply FramePerm.square
  intro i j
  rw [Hom.tensor_mat, Hom.tensor_mat]
  exact mul_comm ..

end

section
variable (E F G H)

def tensorTensorTensorCommPerm :
    FramePerm ((E.tensor F).tensor (G.tensor H)) ((E.tensor G).tensor (F.tensor H)) where
  e := Equiv.prodProdProdComm ..
  frame _ _ _ := mul_mul_mul_comm ..

def tensorTensorTensorComm :
    (E.tensor F).tensor (G.tensor H) ≃ᵥ (E.tensor G).tensor (F.tensor H) :=
  (tensorTensorTensorCommPerm E F G H).iso

theorem tensorTensorTensorComm_symm :
    (tensorTensorTensorComm E F G H).symm = tensorTensorTensorComm E G F H := rfl

theorem tensorTensorTensorComm_inv :
    (tensorTensorTensorComm E F G H).inv = (tensorTensorTensorComm E G F H).hom := rfl

@[simp] theorem tensorTensorTensorComm_tmul (w x y z) :
    (tensorTensorTensorComm E F G H).hom.fiber p
      (tmul _ _ p (tmul E F p w x) (tmul G H p y z)) =
    tmul _ _ p (tmul E G p w y) (tmul F H p x z) :=
  funext fun _ => mul_mul_mul_comm ..

theorem tensorTensorTensorComm_pull (k : AG.Hom Y X) :
    (tensorTensorTensorComm E F G H).pull k =
      tensorTensorTensorComm (E.pull k) (F.pull k) (G.pull k) (H.pull k) := rfl

variable {E F G H}

theorem tensorTensorTensorComm_natural
    (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (h : G ⟶ᵥ G') (k : H ⟶ᵥ H') :
    (tensorTensorTensorComm E' F' G' H').hom.comp ((f.tensor g).tensor (h.tensor k)) =
      ((f.tensor h).tensor (g.tensor k)).comp (tensorTensorTensorComm E F G H).hom := by
  apply FramePerm.square
  intro i j
  simp only [Hom.tensor_mat]
  exact mul_mul_mul_comm ..

end

section
variable (E)

def tensorUnitPerm : FramePerm (E.tensor (triv X Unit)) E where
  e := Equiv.prodPUnit _
  frame _ _ _ := (mul_one _).symm

def tensorUnit : E.tensor (triv X Unit) ≃ᵥ E :=
  (tensorUnitPerm E).iso

@[simp] theorem tensorUnit_tmul (x y) :
    (tensorUnit E).hom.fiber p (tmul _ _ p x y) = y () • x :=
  funext fun _ => mul_comm ..

theorem tensorUnit_inv_fiber (x) :
    (tensorUnit E).inv.fiber p x = tmul _ _ p x 1 :=
  funext fun _ => (mul_one _).symm

theorem tensorUnit_pull (k : AG.Hom Y X) :
    (tensorUnit E).pull k = tensorUnit (E.pull k) := rfl

def unitTensorPerm : FramePerm ((triv X Unit).tensor E) E where
  e := Equiv.punitProd _
  frame _ _ _ := (one_mul _).symm

def unitTensor : (triv X Unit).tensor E ≃ᵥ E :=
  (unitTensorPerm E).iso

@[simp] theorem unitTensor_tmul (x y) :
    (unitTensor E).hom.fiber p (tmul _ _ p x y) = x () • y := rfl

theorem unitTensor_inv_fiber (y) :
    (unitTensor E).inv.fiber p y = tmul _ _ p 1 y :=
  funext fun _ => (one_mul _).symm

theorem unitTensor_pull (k : AG.Hom Y X) :
    (unitTensor E).pull k = unitTensor (E.pull k) := rfl

theorem tensorComm_unitTensor :
    (tensorComm E _).trans (unitTensor E) = tensorUnit E := rfl

variable {E}

theorem tensorUnit_natural (f : E ⟶ᵥ F) :
    (tensorUnit F).hom.comp (f.tensor (triv X Unit).id) =
      f.comp (tensorUnit E).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp

theorem unitTensor_natural (f : E ⟶ᵥ F) :
    (unitTensor F).hom.comp ((triv X Unit).id.tensor f) =
      f.comp (unitTensor E).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp

end

section
variable (E) (L M : Line X)

def tensorLinePerm : FramePerm (E.tensor L.vb) (E.twist L) where
  e := Equiv.prodPUnit _
  frame _ _ _ := mul_comm ..

def tensorLine : E.tensor L.vb ≃ᵥ E.twist L :=
  (tensorLinePerm E L).iso

@[simp] theorem tensorLine_tmul (x y) :
    (tensorLine E L).hom.fiber p (tmul E L.vb p x y) = y () • x :=
  funext fun _ => mul_comm ..

theorem tensorLine_inv_fiber (x) :
    (tensorLine E L).inv.fiber p x = tmul E L.vb p x 1 :=
  funext fun _ => (mul_one _).symm

theorem tensorLine_pull (k : AG.Hom Y X) :
    (tensorLine E L).pull k = tensorLine (E.pull k) (L.pull k) := rfl

def lineTensorPerm (L : Line X) (E : VB X) : FramePerm (L.vb.tensor E) (E.twist L) where
  e := Equiv.punitProd _
  frame _ _ _ := rfl

def lineTensor (L : Line X) (E : VB X) : L.vb.tensor E ≃ᵥ E.twist L :=
  (lineTensorPerm L E).iso

@[simp] theorem lineTensor_tmul (x y) :
    (lineTensor L E).hom.fiber p (tmul L.vb E p x y) = x () • y := rfl

theorem lineTensor_inv_fiber (y) :
    (lineTensor L E).inv.fiber p y = tmul L.vb E p 1 y :=
  funext fun _ => (one_mul _).symm

theorem lineTensor_pull (k : AG.Hom Y X) :
    (lineTensor L E).pull k = lineTensor (L.pull k) (E.pull k) := rfl

theorem tensorComm_lineTensor :
    (tensorComm E _).trans (lineTensor L E) = tensorLine E L := rfl

def lineTensorLinePerm : FramePerm (L.vb.tensor M.vb) (L + M).vb where
  e := Equiv.prodPUnit _
  frame _ _ _ := rfl

def lineTensorLine : L.vb.tensor M.vb ≃ᵥ (L + M).vb :=
  (lineTensorLinePerm L M).iso

theorem lineTensorLine_tmul (x y) :
    (lineTensorLine L M).hom.fiber p (tmul L.vb M.vb p x y) () = x () * y () := rfl

theorem lineTensorLine_pull (k : AG.Hom Y X) :
    (lineTensorLine L M).pull k = lineTensorLine (L.pull k) (M.pull k) := rfl

variable {E}

theorem tensorLine_natural (f : E ⟶ᵥ F) :
    (tensorLine F L).hom.comp (f.tensor L.vb.id) =
      (f.twist L).comp (tensorLine E L).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp [Hom.twist_fiber]

theorem lineTensor_natural (f : E ⟶ᵥ F) :
    (lineTensor L F).hom.comp (L.vb.id.tensor f) =
      (f.twist L).comp (lineTensor L E).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp [Hom.twist_fiber]

variable (E) {L M}

theorem tensorLine_shift (g : L.vb ⟶ᵥ M.vb) :
    (tensorLine E M).hom.comp (E.id.tensor g) =
      (g.section_scalar.shift E).comp (tensorLine E L).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp [Hom.fiber_scalar, Line.Section.shift_apply, mul_smul]
  exact smul_comm ..

theorem lineTensor_shift (g : L.vb ⟶ᵥ M.vb) :
    (lineTensor M E).hom.comp (g.tensor E.id) =
      (g.section_scalar.shift E).comp (lineTensor L E).hom := by
  apply Hom.ext_tmul
  intro q x y
  simp [Hom.fiber_scalar, Line.Section.shift_apply, mul_smul]
  exact smul_comm ..

theorem lineTensorLine_scalar {L' M' : Line X}
    (f : L.vb ⟶ᵥ L'.vb) (g : M.vb ⟶ᵥ M'.vb) :
    ((lineTensorLine L' M').hom.comp ((f.tensor g).comp (lineTensorLine L M).inv)).scalar =
      f.scalar * g.scalar := by
  rw [Hom.scalar, lineTensorLine, lineTensorLine, FramePerm.conjugate_mat, Hom.tensor_mat]
  rfl

end

/-! ## Compatibility with twists -/

section
variable (E F) (L M : Line X)

theorem twist_tensor_frame (p) :
    ((E.twist L).tensor F).frame p = ((E.tensor F).twist L).frame p :=
  Units.ext (Matrix.ext fun _ _ => mul_assoc ..)

theorem twist_tensor : (E.twist L).tensor F = (E.tensor F).twist L :=
  eq_of_frame_eq (twist_tensor_frame E F L)

def twistTensor : (E.twist L).tensor F ≃ᵥ (E.tensor F).twist L :=
  isoOfFrameEq (twist_tensor_frame E F L)

theorem twistTensor_hom_fiber (p) : (twistTensor E F L).hom.fiber p = LinearMap.id := rfl
theorem twistTensor_inv_fiber (p) : (twistTensor E F L).inv.fiber p = LinearMap.id := rfl

theorem tensor_twist_frame (p) :
    (E.tensor (F.twist L)).frame p = ((E.tensor F).twist L).frame p :=
  Units.ext (Matrix.ext fun _ _ => mul_left_comm ..)

theorem tensor_twist : E.tensor (F.twist L) = (E.tensor F).twist L :=
  eq_of_frame_eq (tensor_twist_frame E F L)

def tensorTwist : E.tensor (F.twist L) ≃ᵥ (E.tensor F).twist L :=
  isoOfFrameEq (tensor_twist_frame E F L)

theorem tensorTwist_hom_fiber (p) : (tensorTwist E F L).hom.fiber p = LinearMap.id := rfl
theorem tensorTwist_inv_fiber (p) : (tensorTwist E F L).inv.fiber p = LinearMap.id := rfl

theorem twist_tensor_twist_frame (p) :
    ((E.twist L).tensor (F.twist M)).frame p = ((E.tensor F).twist (L + M)).frame p :=
  Units.ext (Matrix.ext fun _ _ => mul_mul_mul_comm ..)

theorem twist_tensor_twist : (E.twist L).tensor (F.twist M) = (E.tensor F).twist (L + M) :=
  eq_of_frame_eq (twist_tensor_twist_frame E F L M)

def twistTensorTwist : (E.twist L).tensor (F.twist M) ≃ᵥ (E.tensor F).twist (L + M) :=
  isoOfFrameEq (twist_tensor_twist_frame E F L M)

theorem twistTensorTwist_hom_fiber (p) :
    (twistTensorTwist E F L M).hom.fiber p = LinearMap.id := rfl
theorem twistTensorTwist_inv_fiber (p) :
    (twistTensorTwist E F L M).inv.fiber p = LinearMap.id := rfl

variable {E F}

theorem twistTensorTwist_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (twistTensorTwist E' F' L M).hom.comp ((f.twist L).tensor (g.twist M)) =
      ((f.tensor g).twist (L + M)).comp (twistTensorTwist E F L M).hom := rfl

end

/-! ## Bilinearity -/

namespace Hom

def tensorLinear (E E' F F' : VB X) :
    (E ⟶ᵥ E') →ₗ[O X] (F ⟶ᵥ F') →ₗ[O X] (E.tensor F ⟶ᵥ E'.tensor F') :=
  .mk₂ _ tensor add_tensor osmul_tensor tensor_add (fun r f g => tensor_osmul r f g)

@[simp] theorem tensorLinear_apply (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    tensorLinear E E' F F' f g = f.tensor g := rfl

variable {ι : Type*} (s : Finset ι)

@[simp] theorem sum_tensor (f : ι → E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (∑ i ∈ s, f i).tensor g = ∑ i ∈ s, (f i).tensor g :=
  map_sum ((tensorLinear ..).flip g) f s

@[simp] theorem tensor_sum (f : E ⟶ᵥ E') (g : ι → F ⟶ᵥ F') :
    f.tensor (∑ i ∈ s, g i) = ∑ i ∈ s, f.tensor (g i) :=
  map_sum (tensorLinear _ _ _ _ f) g s

theorem tensor_comp_tensor (f : E ⟶ᵥ F) (f' : E' ⟶ᵥ F')
    (g : G ⟶ᵥ E) (g' : G' ⟶ᵥ E') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') :=
  (comp_tensor_comp ..).symm

end Hom

section
variable (X) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem triv_tensor_triv_frame (p) :
    ((triv X ι).tensor (triv X κ)).frame p = (triv X (ι × κ)).frame p := by
  change tensorFrame ((triv X ι).frame p) ((triv X κ).frame p) = _
  rw [triv_frame, triv_frame, triv_frame]
  exact Units.ext Matrix.one_kronecker_one

theorem triv_tensor_triv : (triv X ι).tensor (triv X κ) = triv X (ι × κ) :=
  eq_of_frame_eq (triv_tensor_triv_frame X ι κ)

def trivTensorTriv : (triv X ι).tensor (triv X κ) ≃ᵥ triv X (ι × κ) :=
  isoOfFrameEq (triv_tensor_triv_frame X ι κ)

theorem trivTensorTriv_hom_fiber (p) : (trivTensorTriv X ι κ).hom.fiber p = LinearMap.id := rfl
theorem trivTensorTriv_inv_fiber (p) : (trivTensorTriv X ι κ).inv.fiber p = LinearMap.id := rfl

variable {X ι κ}

theorem Hom.tensor_triv_col (f : triv X ι ⟶ᵥ E) (g : triv X κ ⟶ᵥ F) (i) :
    ((f.tensor g).comp (trivTensorTriv X ι κ).inv).col i =
      tmulΓ E F (f.col i.1) (g.col i.2) := by
  apply Subtype.ext
  rw [col_val]
  change (fun j => (f.tensor g).mat j i) = _
  rw [tensor_mat]
  rfl

end

end OAI.NumberTheory.BSD.AG.VB
