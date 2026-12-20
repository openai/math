module
public import OAI.NumberTheory.BSD.AG.VB.Dual

/-!
# Tensor-Hom adjunction and evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB

open scoped Matrix

variable {X Y : Space} {E F G H E' F' G' : VB X} {p : Point X}

namespace Hom

/-- Currying. -/
def curry (f : E.tensor F ⟶ᵥ G) : E ⟶ᵥ F.hom G :=
  ofAct (fun q =>
    (homFiber F G q).symm.toLinearMap.comp
      ((tmul E F q).compr₂ (f.fiber q))) (by
      intro q s hs
      rw [regAt_homAct_iff]
      intro t ht
      refine (f.regAt (hs.tmul ht)).congr (Filter.Eventually.of_forall fun r => ?_)
      simp)

theorem curry_pull (f : E.tensor F ⟶ᵥ G) (k : AG.Hom Y X) :
    f.curry.pull k =
      (show (E.pull k).tensor (F.pull k) ⟶ᵥ G.pull k from f.pull k).curry := rfl

@[simp] theorem homFiber_curry (f : E.tensor F ⟶ᵥ G) (x y) :
    homFiber F G p (f.curry.fiber p x) y =
      f.fiber p (tmul E F p x y) := by
  change homFiber F G p ((homFiber F G p).symm _) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem homAct_curry (f : E.tensor F ⟶ᵥ G) (s t) :
    homAct F G (f.curry.act s) t = f.act (tmulRaw E F s t) :=
  raw_ext fun _ => by simp

/-- Uncurrying. -/
def uncurry (f : E ⟶ᵥ F.hom G) : E.tensor F ⟶ᵥ G :=
  ofBil (fun q => (homFiber F G q).toLinearMap.comp (f.fiber q))
    (fun _ _ _ hs ht => (f.regAt hs).homAct ht)

theorem uncurry_pull (f : E ⟶ᵥ F.hom G) (k : AG.Hom Y X) :
    f.uncurry.pull k =
      (show E.pull k ⟶ᵥ (F.pull k).hom (G.pull k) from f.pull k).uncurry := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem uncurry_tmul (f : E ⟶ᵥ F.hom G) (x y) :
    f.uncurry.fiber p (tmul E F p x y) =
      homFiber F G p (f.fiber p x) y := by
  unfold uncurry
  rw [ofBil_tmul]
  rfl

theorem uncurry_act (f : E ⟶ᵥ F.hom G) (s t) :
    f.uncurry.act (tmulRaw E F s t) = homAct F G (f.act s) t :=
  raw_ext fun _ => by simp

@[simp] theorem curry_uncurry (f : E ⟶ᵥ F.hom G) : f.uncurry.curry = f :=
  ext_hom fun _ _ _ => by simp

@[simp] theorem uncurry_curry (f : E.tensor F ⟶ᵥ G) : f.curry.uncurry = f :=
  ext_tmul fun _ _ _ => by simp

@[simp] theorem add_curry (f g : E.tensor F ⟶ᵥ G) :
    (f + g).curry = f.curry + g.curry :=
  ext_hom fun _ _ _ => by simp

@[simp] theorem osmul_curry (a : O X) (f : E.tensor F ⟶ᵥ G) :
    (a • f).curry = a • f.curry :=
  ext_hom fun _ _ _ => by simp

end Hom

def curryEquiv (E F G : VB X) :
    (E.tensor F ⟶ᵥ G) ≃ₗ[O X] (E ⟶ᵥ F.hom G) where
  toFun := Hom.curry
  invFun := Hom.uncurry
  left_inv := Hom.uncurry_curry
  right_inv := Hom.curry_uncurry
  map_add' := Hom.add_curry
  map_smul' := Hom.osmul_curry

@[simp] theorem curryEquiv_apply (f : E.tensor F ⟶ᵥ G) :
    curryEquiv E F G f = f.curry := rfl

@[simp] theorem curryEquiv_symm_apply (f : E ⟶ᵥ F.hom G) :
    (curryEquiv E F G).symm f = f.uncurry := rfl

namespace Hom

theorem curry_eq_iff (f : E.tensor F ⟶ᵥ G) (g : E ⟶ᵥ F.hom G) :
    f.curry = g ↔ f = g.uncurry :=
  (curryEquiv E F G).eq_symm_apply.symm

theorem curry_natural (f : E.tensor F ⟶ᵥ G)
    (e : E' ⟶ᵥ E) (g : F' ⟶ᵥ F) (h : G ⟶ᵥ G') :
    (h.comp (f.comp (e.tensor g))).curry =
      (g.hom h).comp (f.curry.comp e) :=
  ext_hom fun _ _ _ => by simp

theorem uncurry_natural (f : E ⟶ᵥ F.hom G)
    (e : E' ⟶ᵥ E) (g : F' ⟶ᵥ F) (h : G ⟶ᵥ G') :
    ((g.hom h).comp (f.comp e)).uncurry =
      h.comp (f.uncurry.comp (e.tensor g)) :=
  ext_tmul fun _ _ _ => by simp

theorem curry_comp (f : E.tensor F ⟶ᵥ G) (e : E' ⟶ᵥ E) :
    f.curry.comp e = (f.comp (e.tensor F.id)).curry :=
  ext_hom fun _ _ _ => by simp

theorem comp_curry (g : G ⟶ᵥ G') (f : E.tensor F ⟶ᵥ G) :
    (g.comp f).curry = (F.id.hom g).comp f.curry :=
  ext_hom fun _ _ _ => by simp

theorem comp_uncurry (f : E ⟶ᵥ F.hom G) (e : E' ⟶ᵥ E) :
    (f.comp e).uncurry = f.uncurry.comp (e.tensor F.id) :=
  ext_tmul fun _ _ _ => by simp

end Hom

/-! ## Coordinates -/

theorem Hom.mat_apply (f : E ⟶ᵥ F) (i j) (R : LR) (x : X R) :
    f.mat i j x = f.fiber ⟨R, x⟩ (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply (f.fiber ⟨R, x⟩) i j

theorem tmul_single_one (E F : VB X) (p : Point X) (i j) :
    tmul E F p (Pi.single i 1) (Pi.single j 1) = Pi.single (i,j) 1 := by
  funext ⟨k,l⟩
  by_cases h : l = j <;> simp [tmul_apply, Pi.single_apply, h]

theorem homFiber_single_one (E F : VB X) (p : Point X) (v i j) :
    homFiber E F p v (Pi.single j 1) i = v (i,j) := by
  rw [homFiber_apply, Matrix.mulVec_single_one]
  rfl

theorem Hom.curry_mat (f : E.tensor F ⟶ᵥ G) (k i) (j : F.ι) :
    f.curry.mat (k, j) i = f.mat k (i,j) := by
  ext R x
  rw [mat_apply, mat_apply, ← tmul_single_one, ← homFiber_curry, homFiber_single_one]

theorem Hom.uncurry_mat (f : E ⟶ᵥ F.hom G) (k i j) :
    f.uncurry.mat k (i, j) = f.mat (k, j) i := by
  rw [← curry_mat, curry_uncurry]

def homCurryPerm (E F G : VB X) :
    FramePerm ((E.tensor F).hom G) (E.hom (F.hom G)) where
  e :=
    { toFun := fun i => ((i.1, i.2.2), i.2.1)
      invFun := fun j => (j.1.1, j.2, j.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  frame _ _ _ :=
    (mul_assoc ..).trans (congrArg _ (mul_comm ..))

def homCurry (E F G : VB X) : (E.tensor F).hom G ≃ᵥ E.hom (F.hom G) :=
  (homCurryPerm E F G).iso

theorem homCurry_toSection (f : E.tensor F ⟶ᵥ G) :
    (homCurry E F G).hom.Γ f.toSection = f.curry.toSection := by
  apply Subtype.ext
  funext ⟨⟨k,j⟩,i⟩
  rw [homCurry, FramePerm.hom_Γ, Hom.toSection_apply, Hom.curry_mat]
  rfl

/-! ## Evaluation and coevaluation -/

def homEval (E F : VB X) : (E.hom F).tensor E ⟶ᵥ F :=
  (E.hom F).id.uncurry

theorem homEval_pull (E F : VB X) (k : AG.Hom Y X) :
    (homEval E F).pull k = homEval (E.pull k) (F.pull k) := rfl

@[simp] theorem homEval_tmul (E F : VB X) (v x) :
    (homEval E F).fiber p (tmul _ _ p v x) = homFiber E F p v x :=
  (E.hom F).id.uncurry_tmul v x

theorem homEval_act (E F : VB X) (v s) :
    (homEval E F).act (tmulRaw _ _ v s) = homAct E F v s :=
  (E.hom F).id.uncurry_act v s

theorem homEval_Γ_toSection (f : E ⟶ᵥ F) (s : E.Γ) :
    (homEval E F).Γ (tmulΓ _ _ f.toSection s) = f.Γ s :=
  Γ_ext fun _ => by simp

theorem homEval_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (homEval E F').comp ((f.hom g).tensor E.id) =
      g.comp ((homEval E' F).comp ((E'.hom F).id.tensor f)) :=
  Hom.ext_tmul fun _ _ _ => by simp

theorem homEval_comp (f : E ⟶ᵥ F.hom G) :
    (homEval F G).comp (f.tensor F.id) = f.uncurry :=
  Hom.ext_tmul fun _ _ _ => by simp

theorem homEval_curry (f : E.tensor F ⟶ᵥ G) :
    (homEval F G).comp (f.curry.tensor F.id) = f := by
  rw [homEval_comp, Hom.uncurry_curry]

def homCoev (E F : VB X) : E ⟶ᵥ F.hom (E.tensor F) :=
  (E.tensor F).id.curry

@[simp] theorem homFiber_homCoev (E F : VB X) (x y) :
    homFiber F (E.tensor F) p ((homCoev E F).fiber p x) y = tmul E F p x y :=
  (E.tensor F).id.homFiber_curry x y

theorem homCoev_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (F.id.hom (f.tensor g)).comp (homCoev E F) =
      (g.hom (E'.tensor F').id).comp ((homCoev E' F').comp f) :=
  Hom.ext_hom fun _ _ _ => by simp

theorem comp_homCoev (f : E.tensor F ⟶ᵥ G) :
    (F.id.hom f).comp (homCoev E F) = f.curry :=
  Hom.ext_hom fun _ _ _ => by simp

theorem uncurry_homCoev (f : E ⟶ᵥ F.hom G) :
    (F.id.hom f.uncurry).comp (homCoev E F) = f := by
  rw [comp_homCoev, Hom.curry_uncurry]

/-- Pairing of dual with bundle. -/
def pair (E : VB X) : E.dual.tensor E ⟶ᵥ triv X Unit :=
  E.dual.trace

@[simp] theorem pair_tmul (E : VB X) (φ x) :
    E.pair.fiber p (tmul E.dual E p φ x) () = dualFiber E p φ x := rfl

theorem pair_eq (E : VB X) :
    E.pair = E.trace.comp (tensorComm E.dual E).hom := rfl

theorem pair_natural (f : E ⟶ᵥ F) :
    E.pair.comp (f.dual.tensor E.id) =
      F.pair.comp (F.dual.id.tensor f) := by
  refine Hom.ext_tmul fun q φ x => funext ?_
  rintro ⟨⟩
  simp

theorem homEval_pair (E F : VB X) :
    homEval E F =
      (tensorUnit F).hom.comp
        ((F.id.tensor E.pair).comp (tensorAssoc F E.dual E).hom) := by
  refine Hom.ext_tmul fun q v x => ?_
  induction v using tensor_induction F E.dual q with
  | tmul y φ =>
    change _ = (tensorUnit F).hom.fiber q
      ((F.id.tensor E.pair).fiber q
        ((tensorAssoc F E.dual E).hom.fiber q
          (tmul (F.tensor E.dual) E q (tmul F E.dual q y φ) x)))
    simp
  | add _ _ h k => simp only [map_add, LinearMap.add_apply, h, k]

theorem homCoev_coev (E F : VB X) :
    homCoev E F =
      (tensorAssoc E F F.dual).inv.comp
        ((E.id.tensor F.coev).comp (tensorUnit E).inv) := by
  refine Hom.ext fun q => LinearMap.ext fun x => ?_
  rw [Hom.comp_fiber, Hom.comp_fiber, LinearMap.comp_apply, LinearMap.comp_apply,
    tensorUnit_inv_fiber, Hom.tensor_tmul, id_fiber, LinearMap.id_apply]
  funext ⟨⟨i,j⟩,k⟩
  change (homCoev E F).fiber q x ((i,j),k) =
    x i * F.coev.fiber q 1 (j,k)
  rw [← homFiber_single_one F (E.tensor F) q ((homCoev E F).fiber q x),
    ← homFiber_single_one F F q (F.coev.fiber q 1),
    homFiber_homCoev, homFiber_coev, Pi.one_apply, one_smul]
  rfl

theorem homEval_coev (E : VB X) :
    (homEval E E).comp (E.coev.tensor E.id) = (unitTensor E).hom :=
  Hom.ext_tmul fun _ _ _ => by simp

theorem coev_dual (E : VB X) :
    E.dual.coev = (tensorComm E E.dual).hom.comp E.coev := by
  refine Hom.ext fun q => LinearMap.ext fun a => ?_
  funext ⟨i,j⟩
  change E.dual.coev.fiber q a (i,j) = E.coev.fiber q a (j,i)
  rw [← homFiber_single_one E.dual E.dual q (E.dual.coev.fiber q a),
    ← homFiber_single_one E E q (E.coev.fiber q a), homFiber_coev, homFiber_coev]
  simp [Pi.single_apply, eq_comm]

/-! ## Composition -/

def homComp (E F G : VB X) : (F.hom G).tensor (E.hom F) ⟶ᵥ E.hom G :=
  ((homEval F G).comp
    (((F.hom G).id.tensor (homEval E F)).comp (tensorAssoc _ _ _).hom)).curry

@[simp] theorem homFiber_homComp (E F G : VB X) (v u x) :
    homFiber E G p ((homComp E F G).fiber p (tmul _ _ p v u)) x =
      homFiber F G p v (homFiber E F p u x) := by simp [homComp]

theorem Hom.ext_tmul_hom {f g : E.tensor F ⟶ᵥ G.hom H}
    (h : ∀ q x y z, homFiber G H q (f.fiber q (tmul E F q x y)) z =
      homFiber G H q (g.fiber q (tmul E F q x y)) z) : f = g :=
  Hom.ext_tmul fun q x y => (homFiber G H q).injective (LinearMap.ext (h q x y))

theorem Hom.ext_tmul_tmul {f g : (E.tensor F).tensor G ⟶ᵥ H}
    (h : ∀ q x y z, f.fiber q (tmul _ _ q (tmul E F q x y) z) =
      g.fiber q (tmul _ _ q (tmul E F q x y) z)) : f = g := by
  refine ext_tmul fun q u z => ?_
  induction u using tensor_induction E F q with
  | tmul => exact h ..
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]

theorem homComp_assoc (E F G H : VB X) :
    (homComp E F H).comp ((homComp F G H).tensor (E.hom F).id) =
      (homComp E G H).comp
        (((G.hom H).id.tensor (homComp E F G)).comp (tensorAssoc _ _ _).hom) := by
  refine Hom.ext_tmul_tmul fun q u v w =>
    (homFiber E H q).injective (LinearMap.ext fun x => ?_)
  simp

theorem homComp_coev (E F : VB X) :
    (homComp E F F).comp (F.coev.tensor (E.hom F).id) =
      (unitTensor _).hom :=
  Hom.ext_tmul_hom fun _ _ _ _ => by simp

theorem homComp_coev' (E F : VB X) :
    (homComp E E F).comp ((E.hom F).id.tensor E.coev) =
      (tensorUnit _).hom :=
  Hom.ext_tmul_hom fun _ _ _ _ => by simp

theorem homComp_natural (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (h : G ⟶ᵥ G') :
    (homComp E' F' G').comp ((F'.id.hom h).tensor (f.hom g)) =
      (f.hom h).comp ((homComp E F G).comp ((g.hom G.id).tensor (E.hom F).id)) :=
  Hom.ext_tmul_hom fun _ _ _ _ => by simp

theorem homComp_Γ (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (homComp E F G).Γ (tmulΓ _ _ g.toSection f.toSection) =
      (g.comp f).toSection :=
  Γ_ext fun p => (homFiber E G p).injective (LinearMap.ext fun _ => by simp)

/-! ## Tensor of homs -/

def tensorHom (E E' F F' : VB X) :
    (E.hom E').tensor (F.hom F') ≃ᵥ (E.tensor F).hom (E'.tensor F') :=
  tensorTensorTensorComm E' E.dual F' F.dual

@[simp] theorem homFiber_tensorHom (E E' F F' : VB X) (u v x y) :
    homFiber (E.tensor F) (E'.tensor F') p
      ((tensorHom E E' F F').hom.fiber p (tmul _ _ p u v))
      (tmul E F p x y) =
    tmul E' F' p (homFiber E E' p u x) (homFiber F F' p v y) := by
  simp only [homFiber_apply]
  exact kronecker_mulVec_outer (rows.symm u) (rows.symm v) x y

theorem tensorHom_natural {G' H' : VB X}
    (e : E' ⟶ᵥ E) (f : F' ⟶ᵥ F) (g : G ⟶ᵥ G') (h : H ⟶ᵥ H') :
    (tensorHom E' G' F' H').hom.comp ((e.hom g).tensor (f.hom h)) =
      ((e.tensor f).hom (g.tensor h)).comp (tensorHom E G F H).hom := by
  refine Hom.ext_tmul fun p u v =>
    (homFiber _ _ p).injective (tensor_ext _ _ p fun x y => ?_)
  simp

theorem tensorHom_Γ (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (tensorHom E E' F F').hom.Γ (tmulΓ _ _ f.toSection g.toSection) =
      (f.tensor g).toSection :=
  Γ_ext fun p => (homFiber _ _ p).injective (tensor_ext _ _ p fun _ _ => by simp)

/-! ## Lines -/

def lineHom (L : Line X) (E : VB X) : L.vb.hom E ≃ᵥ E.twist (-L) :=
  tensorLine E (-L)

def homLine (E : VB X) (L : Line X) : E.hom L.vb ≃ᵥ E.dual.twist L :=
  lineTensor L E.dual

def unitHom (E : VB X) : (triv X Unit).hom E ≃ᵥ E := tensorUnit E

def homUnit (E : VB X) : E.hom (triv X Unit) ≃ᵥ E.dual := unitTensor E.dual

def lineHomLine (L M : Line X) : L.vb.hom M.vb ≃ᵥ (M - L).vb :=
  lineTensorLine M (-L)

def lineHomEquiv (L : Line X) (E : VB X) :
    (L.vb ⟶ᵥ E) ≃ₗ[O X] (E.twist (-L)).Γ :=
  homEquiv L.vb E ≪≫ₗ (lineHom L E).Γ

def homLineEquiv (E : VB X) (L : Line X) :
    (E ⟶ᵥ L.vb) ≃ₗ[O X] (E.dual.twist L).Γ :=
  homEquiv E L.vb ≪≫ₗ (homLine E L).Γ

def homUnitEquiv (E : VB X) :
    (E ⟶ᵥ triv X Unit) ≃ₗ[O X] E.dual.Γ :=
  homEquiv E _ ≪≫ₗ (homUnit E).Γ

variable {L M : Line X}

theorem lineHomEquiv_val (f : L.vb ⟶ᵥ E) (i) :
    (lineHomEquiv L E f).val i = f.mat i () :=
  (tensorLinePerm E (-L)).hom_Γ f.toSection i

theorem homLineEquiv_val (f : E ⟶ᵥ L.vb) (i) :
    (homLineEquiv E L f).val i = f.mat () i :=
  (lineTensorPerm L E.dual).hom_Γ f.toSection i

theorem homUnitEquiv_val (f : E ⟶ᵥ triv X Unit) (i) :
    (homUnitEquiv E f).val i = f.mat () i :=
  (unitTensorPerm E.dual).hom_Γ f.toSection i

theorem unitHom_toSection (f : triv X Unit ⟶ᵥ E) :
    (unitHom E).hom.Γ f.toSection = f.col () :=
  Subtype.ext (funext fun i => (tensorUnitPerm E).hom_Γ f.toSection i)

theorem lineHomLine_toSection (f : L.vb ⟶ᵥ M.vb) :
    (M - L).ΓEquiv ((lineHomLine L M).hom.Γ f.toSection) = L.homEquiv M f :=
  Subtype.ext ((lineTensorLinePerm M (-L)).hom_Γ f.toSection ())

set_option backward.isDefEq.respectTransparency false in
theorem lineHomEquiv_pull (f : L.vb ⟶ᵥ E) (k : AG.Hom Y X) :
    lineHomEquiv (L.pull k) (E.pull k) (f.pull k) =
      (E.twist (-L)).Γpull k (lineHomEquiv L E f) := by
  apply Subtype.ext
  change (lineHomEquiv (L.pull k) (E.pull k) (f.pull k)).val =
    ((E.twist (-L)).Γpull k (lineHomEquiv L E f)).val
  funext i
  rw [Γpull_val, pullRaw_apply, lineHomEquiv_val, lineHomEquiv_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem homLineEquiv_pull (f : E ⟶ᵥ L.vb) (k : AG.Hom Y X) :
    homLineEquiv (E.pull k) (L.pull k) (f.pull k) =
      (E.dual.twist L).Γpull k (homLineEquiv E L f) := by
  apply Subtype.ext
  change (homLineEquiv (E.pull k) (L.pull k) (f.pull k)).val =
    ((E.dual.twist L).Γpull k (homLineEquiv E L f)).val
  funext i
  rw [Γpull_val, pullRaw_apply, homLineEquiv_val, homLineEquiv_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem homUnitEquiv_pull (f : E ⟶ᵥ triv X Unit) (k : AG.Hom Y X) :
    homUnitEquiv (E.pull k) (f.pull k) =
      E.dual.Γpull k (homUnitEquiv E f) := by
  apply Subtype.ext
  change (homUnitEquiv (E.pull k) (f.pull k)).val =
    (E.dual.Γpull k (homUnitEquiv E f)).val
  funext i
  rw [Γpull_val, pullRaw_apply, homUnitEquiv_val, homUnitEquiv_val]
  rfl

def isoTwistEq (E : VB X) (h : L = M) : E.twist L ≃ᵥ E.twist M :=
  isoOfFrameEq (by subst M; exact fun _ => rfl)

theorem isoTwistEq_hom_fiber (E : VB X) (h : L = M) (p) :
    (isoTwistEq E h).hom.fiber p = LinearMap.id := rfl
theorem isoTwistEq_inv_fiber (E : VB X) (h : L = M) (p) :
    (isoTwistEq E h).inv.fiber p = LinearMap.id := rfl

section
variable (E F L M)

theorem twist_hom_twist :
    (E.twist L).hom (F.twist M) = (E.hom F).twist (M - L) :=
  twist_tensor_twist F E.dual M (-L)

theorem twist_hom_twist_self : (E.twist L).hom (F.twist L) = E.hom F := by
  rw [twist_hom_twist, sub_self, twist_zero]

def twistHomTwist : (E.twist L).hom (F.twist M) ≃ᵥ (E.hom F).twist (M - L) :=
  twistTensorTwist F E.dual M (-L)

def twistHomTwistSelf : (E.twist L).hom (F.twist L) ≃ᵥ E.hom F :=
  (twistHomTwist E F L L).trans
    ((isoTwistEq (E.hom F) (sub_self L)).trans (isoTwistZero _))

theorem twistHomTwist_hom_fiber (p) :
    (twistHomTwist E F L M).hom.fiber p = LinearMap.id := rfl
theorem twistHomTwist_inv_fiber (p) :
    (twistHomTwist E F L M).inv.fiber p = LinearMap.id := rfl

theorem twistHomTwistSelf_hom_fiber (p) :
    (twistHomTwistSelf E F L).hom.fiber p = LinearMap.id := rfl
theorem twistHomTwistSelf_inv_fiber (p) :
    (twistHomTwistSelf E F L).inv.fiber p = LinearMap.id := rfl

variable {E F}

theorem twistHomTwistSelf_toSection (f : E ⟶ᵥ F) :
    (twistHomTwistSelf E F L).hom.Γ (f.twist L).toSection = f.toSection := by
  apply Γ_ext
  intro q
  rw [Hom.eval_Γ, twistHomTwistSelf_hom_fiber]
  rfl

end

end OAI.NumberTheory.BSD.AG.VB
