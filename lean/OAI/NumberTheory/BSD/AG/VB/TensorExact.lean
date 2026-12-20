module
public import OAI.NumberTheory.BSD.AG.VB.Hom
public import OAI.NumberTheory.BSD.AG.VB.Detect
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.AG.VB.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Exactness of tensor product and duality, distributivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

open Function

variable {X Y : Space} {E F G E' F' : VB X}
variable {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} {f' : E' ⟶ᵥ F'}

/-! ## Tensor -/

namespace Hom

theorem tensor_injective {p}
    (h : Injective (f.fiber p)) (h' : Injective (f'.fiber p)) :
    Injective ((f.tensor f').fiber p) := by
  intro x y he
  obtain ⟨x, rfl⟩ := (tensorFiber E E' p).surjective x
  obtain ⟨y, rfl⟩ := (tensorFiber E E' p).surjective y
  rw [tensor_tensorFiber, tensor_tensorFiber] at he
  rw [TensorProduct.map_injective_of_flat_flat _ _ h h'
    ((tensorFiber F F' p).injective he)]

theorem tensor_surjective {p}
    (h : Surjective (f.fiber p)) (h' : Surjective (f'.fiber p)) :
    Surjective ((f.tensor f').fiber p) := by
  intro y
  obtain ⟨y, rfl⟩ := (tensorFiber F F' p).surjective y
  obtain ⟨x, rfl⟩ := TensorProduct.map_surjective h h' y
  exact ⟨_, tensor_tensorFiber ..⟩

theorem Inj.tensor (h : f.Inj) (h' : f'.Inj) : (f.tensor f').Inj :=
  fun p => tensor_injective (h p) (h' p)

theorem Surj.tensor (h : f.Surj) (h' : f'.Surj) : (f.tensor f').Surj :=
  fun p => tensor_surjective (h p) (h' p)

theorem Bij.tensor (h : f.Bij) (h' : f'.Bij) : (f.tensor f').Bij :=
  bij_iff.mpr ⟨h.inj.tensor h'.inj, h.surj.tensor h'.surj⟩

theorem tensor_exact_iff {G' : VB X} {g' : F' ⟶ᵥ G'} :
    (f.tensor f').Exact (g.tensor g') ↔
    ∀ p, Function.Exact (TensorProduct.map (f.fiber p) (f'.fiber p))
      (TensorProduct.map (g.fiber p) (g'.fiber p)) :=
  forall_congr' fun p =>
    (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
      (tensorFiber E E' p).toLinearMap (tensorFiber F F' p).toLinearMap
      (tensorFiber G G' p).toLinearMap
      (LinearMap.ext (tensor_tensorFiber f f')) (LinearMap.ext (tensor_tensorFiber g g'))
      (tensorFiber ..).surjective (tensorFiber ..).bijective (tensorFiber ..).injective).symm

theorem Exact.tensor_id (h : f.Exact g) (H : VB X) :
    (f.tensor H.id).Exact (g.tensor H.id) :=
  tensor_exact_iff.mpr fun p => Module.Flat.rTensor_exact (H.Fiber p) (h p)

theorem Exact.id_tensor (h : f.Exact g) (H : VB X) :
    (H.id.tensor f).Exact (H.id.tensor g) :=
  tensor_exact_iff.mpr fun p => Module.Flat.lTensor_exact (H.Fiber p) (h p)

end Hom

theorem SES.tensor_id (h : SES f g) (H : VB X) :
    SES (f.tensor H.id) (g.tensor H.id) :=
  ⟨h.inj.tensor H.inj_id, h.exact.tensor_id H, h.surj.tensor H.surj_id⟩

theorem SES.id_tensor (h : SES f g) (H : VB X) :
    SES (H.id.tensor f) (H.id.tensor g) :=
  ⟨H.inj_id.tensor h.inj, h.exact.id_tensor H, H.surj_id.tensor h.surj⟩

/-! ## Dual -/

namespace Hom

theorem dual_injective {p} (h : Surjective (f.fiber p)) :
    Injective (f.dual.fiber p) := by
  intro φ ψ he
  apply (dualFiber F p).injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := h y
  rw [← dualFiber_dual, ← dualFiber_dual, he]

theorem dual_surjective {p} (h : SplitInj (f.fiber p)) :
    Surjective (f.dual.fiber p) := by
  obtain ⟨r, hr⟩ := h
  intro φ
  refine ⟨(dualFiber F p).symm ((dualFiber E p φ).comp r),
    (dualFiber E p).injective (LinearMap.ext fun x => ?_)⟩
  rw [dualFiber_dual, LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply, ← LinearMap.comp_apply (f := r), hr, LinearMap.id_apply]

theorem Surj.dual (h : f.Surj) : f.dual.Inj := fun p => dual_injective (h p)

theorem Inj.dual (h : f.Inj) : f.dual.Surj := fun p => dual_surjective (h.split p)

theorem Bij.dual (h : f.Bij) : f.dual.Bij :=
  bij_iff.mpr ⟨h.surj.dual, h.inj.dual⟩

theorem dual_surj_iff : f.dual.Surj ↔ f.Inj :=
  ⟨fun h => by simpa only [dual_dual] using! h.dual, Inj.dual⟩

theorem dual_inj_iff : f.dual.Inj ↔ f.Surj :=
  ⟨fun h => by simpa only [dual_dual] using! h.dual, Surj.dual⟩

theorem dual_bij_iff : f.dual.Bij ↔ f.Bij :=
  ⟨fun h => by simpa only [dual_dual] using! h.dual, Bij.dual⟩

end Hom

theorem SES.dual (h : SES f g) : SES g.dual f.dual :=
  ses_iff.mpr fun p =>
    (SES.of_rank_le (by rw [← Hom.comp_dual, h.comp_zero, Hom.zero_dual])
      h.surj.dual h.inj.dual (by simp [h.rank_eq p, add_comm])).fiber p

theorem dual_ses_iff : SES g.dual f.dual ↔ SES f g :=
  ⟨fun h => by simpa only [Hom.dual_dual] using! h.dual, SES.dual⟩

/-! ## Internal Hom -/

theorem Hom.Surj.hom (h : f.Surj) (h' : f'.Inj) : (f.hom f').Inj :=
  h'.tensor h.dual

theorem Hom.Inj.hom (h : f.Inj) (h' : f'.Surj) : (f.hom f').Surj :=
  h'.tensor h.dual

theorem Hom.Bij.hom (h : f.Bij) (h' : f'.Bij) : (f.hom f').Bij :=
  h'.tensor h.dual

theorem SES.hom_id (h : SES f g) (H : VB X) :
    SES (g.hom H.id) (f.hom H.id) :=
  h.dual.id_tensor H

theorem SES.id_hom (h : SES f g) (H : VB X) :
    SES (H.id.hom f) (H.id.hom g) := by
  change SES (f.tensor H.id.dual) (g.tensor H.id.dual)
  rw [Hom.id_dual]
  exact h.tensor_id H.dual

/-! ## Distributivity over finite products -/

open scoped Matrix

variable {p : Point X}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B C : ι → VB X}

theorem pi_frame_val (B : ι → VB X) (q : Point X) :
    ((pi B).frame q).val = Matrix.blockDiagonal' (fun i => ((B i).frame q).val) := by
  change (piFrameAt B q).val = _
  rw [piFrameAt_eq]
  rfl

def piTensorPerm (B : ι → VB X) (E : VB X) :
    FramePerm ((pi B).tensor E) (pi fun i => (B i).tensor E) where
  e := Equiv.sigmaProdDistrib (fun i => (B i).ι) E.ι
  frame q := by
    rintro ⟨⟨i,j⟩,x⟩ ⟨⟨k,l⟩,y⟩
    change _ = ((pi B).frame q).val ⟨i,j⟩ ⟨k,l⟩ * (E.frame q).val x y
    rw [pi_frame_val, pi_frame_val]
    change Matrix.blockDiagonal' (fun i => (((B i).tensor E).frame q).val) ⟨i,j,x⟩ ⟨k,l,y⟩ = _
    by_cases h : i = k
    · subst k
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h,
        zero_mul]

def piTensor (B : ι → VB X) (E : VB X) :
    (pi B).tensor E ≃ᵥ pi fun i => (B i).tensor E :=
  (piTensorPerm B E).iso

def tensorPi (E : VB X) (B : ι → VB X) :
    E.tensor (pi B) ≃ᵥ pi fun i => E.tensor (B i) :=
  (tensorComm E _).trans ((piTensor B E).trans (Iso.pi fun _ => tensorComm _ E))

theorem piTensor_pull (B : ι → VB X) (E : VB X) (k : AG.Hom Y X) :
    (piTensor B E).pull k = piTensor (fun i => (B i).pull k) (E.pull k) := rfl

theorem tensorPi_pull (E : VB X) (B : ι → VB X) (k : AG.Hom Y X) :
    (tensorPi E B).pull k = tensorPi (E.pull k) (fun i => (B i).pull k) := rfl

variable (B E)

@[simp] theorem proj_piTensor (i : ι) :
    (proj _ i).comp (piTensor B E).hom = (proj B i).tensor E.id := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

-- E binder before B (outer variable)
@[simp] theorem proj_tensorPi (i : ι) :
    (proj _ i).comp (tensorPi E B).hom = E.id.tensor (proj B i) := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

theorem piTensor_single (i : ι) :
    (piTensor B E).hom.comp ((single B i).tensor E.id) =
      single (fun i => (B i).tensor E) i := by
  apply pi_ext
  intro j
  rw [← Hom.assoc, proj_piTensor, Hom.tensor_comp_tensor]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem tensorPi_single (i : ι) :
    (tensorPi E B).hom.comp (E.id.tensor (single B i)) =
      single (fun i => E.tensor (B i)) i := by
  apply pi_ext
  intro j
  rw [← Hom.assoc, proj_tensorPi, Hom.tensor_comp_tensor]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

variable {B E}

theorem piTensor_natural (b : ∀ i, B i ⟶ᵥ C i) (e : E ⟶ᵥ F) :
    (piTensor C F).hom.comp ((piMap b).tensor e) =
      (piMap fun i => (b i).tensor e).comp (piTensor B E).hom := by
  apply pi_ext
  intro i
  rw [← Hom.assoc, proj_piTensor, Hom.tensor_comp_tensor, proj_piMap,
    ← Hom.assoc, proj_piMap, Hom.assoc, proj_piTensor, Hom.tensor_comp_tensor]
  rfl

theorem tensorPi_natural (e : E ⟶ᵥ F) (b : ∀ i, B i ⟶ᵥ C i) :
    (tensorPi F C).hom.comp (e.tensor (piMap b)) =
      (piMap fun i => e.tensor (b i)).comp (tensorPi E B).hom := by
  apply pi_ext
  intro i
  rw [← Hom.assoc, proj_tensorPi, Hom.tensor_comp_tensor, proj_piMap,
    ← Hom.assoc, proj_piMap, Hom.assoc, proj_tensorPi, Hom.tensor_comp_tensor]
  rfl

variable (B)

theorem pi_dual_frame (q) :
    (pi B).dual.frame q = (pi fun i => (B i).dual).frame q := by
  apply Units.ext
  rw [pi_frame_val]
  change ((piFrameAt B q)⁻¹).valᵀ = _
  rw [piFrameAt_eq]
  exact Matrix.blockDiagonal'_transpose (fun i => (((B i).frame q)⁻¹).val)

theorem pi_dual : (pi B).dual = pi fun i => (B i).dual :=
  eq_of_frame_eq (pi_dual_frame B)

def piDual : (pi B).dual ≃ᵥ pi fun i => (B i).dual :=
  isoOfFrameEq (pi_dual_frame B)

theorem piDual_hom_fiber (p) : (piDual B).hom.fiber p = LinearMap.id := rfl
theorem piDual_inv_fiber (p) : (piDual B).inv.fiber p = LinearMap.id := rfl

theorem dualFiber_pi (v x) :
    dualFiber (pi B) p v x =
      ∑ i, dualFiber (B i) p
        (piFiber _ p ((piDual B).hom.fiber p v) i) (piFiber B p x i) :=
  Fintype.sum_sigma (fun j => v j * x j)

@[simp] theorem proj_piDual (i : ι) :
    (proj _ i).comp (piDual B).hom = (single B i).dual := by
  refine Hom.ext_apply fun q v => (dualFiber _ q).injective (LinearMap.ext fun x => ?_)
  rw [Hom.dualFiber_dual, dualFiber_pi, single_fiber, LinearEquiv.apply_symm_apply,
    Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]; rfl
  · intro j hj
    rw [Pi.single_eq_of_ne hj, map_zero]

theorem piDual_proj (i : ι) :
    (piDual B).hom.comp (proj B i).dual = single (fun i => (B i).dual) i := by
  apply pi_ext
  intro j
  rw [← Hom.assoc, proj_piDual, ← Hom.comp_dual]
  by_cases h : j = i
  · subst j; simp
  · rw [proj_single_of_ne _ (Ne.symm h), proj_single_of_ne _ h, Hom.zero_dual]

variable {B}

theorem piDual_natural (b : ∀ i, B i ⟶ᵥ C i) :
    (piDual B).hom.comp (piMap b).dual =
      (piMap fun i => (b i).dual).comp (piDual C).hom := by
  apply pi_ext
  intro i
  rw [← Hom.assoc, proj_piDual, ← Hom.comp_dual, piMap_single, Hom.comp_dual,
    ← Hom.assoc, proj_piMap, Hom.assoc, proj_piDual]

end

/-! ## Distributivity over binary products -/

section
variable (E F G)

theorem prod_frame_val (q : Point X) :
    ((E.prod F).frame q).val = Matrix.fromBlocks (E.frame q).val 0 0 (F.frame q).val := by
  change (prodFrameAt E F q).val = _
  rw [prodFrameAt_eq]
  rfl

def prodTensorDistribPerm :
    FramePerm ((E.prod F).tensor G) ((E.tensor G).prod (F.tensor G)) where
  e := Equiv.sumProdDistrib ..
  frame q i j := by
    change _ = ((E.prod F).frame q).val i.1 j.1 * (G.frame q).val i.2 j.2
    rw [prod_frame_val, prod_frame_val]
    rcases i with ⟨i|i, x⟩ <;> rcases j with ⟨j|j, y⟩
    · rfl
    · exact (zero_mul ((G.frame q).val x y)).symm
    · exact (zero_mul ((G.frame q).val x y)).symm
    · rfl

def prodTensorDistrib :
    (E.prod F).tensor G ≃ᵥ (E.tensor G).prod (F.tensor G) :=
  (prodTensorDistribPerm E F G).iso

def tensorProdDistrib :
    E.tensor (F.prod G) ≃ᵥ (E.tensor F).prod (E.tensor G) :=
  (tensorComm E _).trans ((prodTensorDistrib F G E).trans
    ((tensorComm F E).prod (tensorComm G E)))

@[simp] theorem fst_prodTensorDistrib :
    (fst _ _).comp (prodTensorDistrib E F G).hom = (fst E F).tensor G.id := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

@[simp] theorem snd_prodTensorDistrib :
    (snd _ _).comp (prodTensorDistrib E F G).hom = (snd E F).tensor G.id := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

@[simp] theorem fst_tensorProdDistrib :
    (fst _ _).comp (tensorProdDistrib E F G).hom = E.id.tensor (fst F G) := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

@[simp] theorem snd_tensorProdDistrib :
    (snd _ _).comp (tensorProdDistrib E F G).hom = E.id.tensor (snd F G) := by
  refine Hom.ext_tmul fun q x y => ?_
  rw [Hom.tensor_tmul]
  rfl

theorem prodTensorDistrib_pull (k : AG.Hom Y X) :
    (prodTensorDistrib E F G).pull k =
      prodTensorDistrib (E.pull k) (F.pull k) (G.pull k) := rfl

theorem tensorProdDistrib_pull (k : AG.Hom Y X) :
    (tensorProdDistrib E F G).pull k =
      tensorProdDistrib (E.pull k) (F.pull k) (G.pull k) := rfl

variable {E F G} {G' : VB X}

theorem prodTensorDistrib_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (h : G ⟶ᵥ G') :
    (prodTensorDistrib E' F' G').hom.comp ((prodMap f g).tensor h) =
      (prodMap (f.tensor h) (g.tensor h)).comp (prodTensorDistrib E F G).hom := by
  apply prod_ext
  · rw [← Hom.assoc, fst_prodTensorDistrib, Hom.tensor_comp_tensor, fst_prodMap,
      ← Hom.assoc, fst_prodMap, Hom.assoc, fst_prodTensorDistrib, Hom.tensor_comp_tensor,
      Hom.id_comp, Hom.comp_id]
  · rw [← Hom.assoc, snd_prodTensorDistrib, Hom.tensor_comp_tensor, snd_prodMap,
      ← Hom.assoc, snd_prodMap, Hom.assoc, snd_prodTensorDistrib, Hom.tensor_comp_tensor,
      Hom.id_comp, Hom.comp_id]

theorem tensorProdDistrib_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (h : G ⟶ᵥ G') :
    (tensorProdDistrib E' F' G').hom.comp (f.tensor (prodMap g h)) =
      (prodMap (f.tensor g) (f.tensor h)).comp (tensorProdDistrib E F G).hom := by
  apply prod_ext
  · rw [← Hom.assoc, fst_tensorProdDistrib, Hom.tensor_comp_tensor, fst_prodMap,
      ← Hom.assoc, fst_prodMap, Hom.assoc, fst_tensorProdDistrib, Hom.tensor_comp_tensor,
      Hom.id_comp, Hom.comp_id]
  · rw [← Hom.assoc, snd_tensorProdDistrib, Hom.tensor_comp_tensor, snd_prodMap,
      ← Hom.assoc, snd_prodMap, Hom.assoc, snd_tensorProdDistrib, Hom.tensor_comp_tensor,
      Hom.id_comp, Hom.comp_id]

variable (E F)

theorem prod_dual_frame (q) :
    (E.prod F).dual.frame q = (E.dual.prod F.dual).frame q := by
  apply Units.ext
  rw [prod_frame_val]
  change ((prodFrameAt E F q)⁻¹).valᵀ = _
  rw [prodFrameAt_eq]
  exact Matrix.fromBlocks_transpose _ 0 0 _

theorem prod_dual : (E.prod F).dual = E.dual.prod F.dual :=
  eq_of_frame_eq (prod_dual_frame E F)

def prodDual : (E.prod F).dual ≃ᵥ E.dual.prod F.dual :=
  isoOfFrameEq (prod_dual_frame E F)

theorem prodDual_hom_fiber (p) : (prodDual E F).hom.fiber p = LinearMap.id := rfl
theorem prodDual_inv_fiber (p) : (prodDual E F).inv.fiber p = LinearMap.id := rfl

theorem dualFiber_prod (v x) :
    dualFiber (E.prod F) p v x =
      dualFiber E p (prodFiber _ _ p ((prodDual E F).hom.fiber p v)).1 (prodFiber E F p x).1 +
      dualFiber F p (prodFiber _ _ p ((prodDual E F).hom.fiber p v)).2 (prodFiber E F p x).2 :=
  Fintype.sum_sum_type (fun i => v i * x i)

@[simp] theorem fst_prodDual :
    (fst _ _).comp (prodDual E F).hom = (inl E F).dual := by
  refine Hom.ext_apply fun q v => (dualFiber _ q).injective (LinearMap.ext fun x => ?_)
  rw [Hom.dualFiber_dual, dualFiber_prod]
  simp

@[simp] theorem snd_prodDual :
    (snd _ _).comp (prodDual E F).hom = (inr E F).dual := by
  refine Hom.ext_apply fun q v => (dualFiber _ q).injective (LinearMap.ext fun x => ?_)
  rw [Hom.dualFiber_dual, dualFiber_prod]
  simp

theorem prodDual_fst :
    (prodDual E F).hom.comp (fst E F).dual = inl _ _ := by
  apply prod_ext <;> simp [← Hom.assoc, ← Hom.comp_dual]

theorem prodDual_snd :
    (prodDual E F).hom.comp (snd E F).dual = inr _ _ := by
  apply prod_ext <;> simp [← Hom.assoc, ← Hom.comp_dual]

variable {E F}

theorem prodDual_natural (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (prodDual E F).hom.comp (prodMap f g).dual =
      (prodMap f.dual g.dual).comp (prodDual E' F').hom := by
  apply prod_ext
  · rw [← Hom.assoc, fst_prodDual, ← Hom.comp_dual, prodMap_inl, Hom.comp_dual,
      ← Hom.assoc, fst_prodMap, Hom.assoc, fst_prodDual]
  · rw [← Hom.assoc, snd_prodDual, ← Hom.comp_dual, prodMap_inr, Hom.comp_dual,
      ← Hom.assoc, snd_prodMap, Hom.assoc, snd_prodDual]

end

end OAI.NumberTheory.BSD.AG.VB
