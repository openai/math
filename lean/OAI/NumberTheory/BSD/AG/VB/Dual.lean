module
public import OAI.NumberTheory.BSD.AG.VB.Tensor
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Duality, trace and contraction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

open scoped Matrix Kronecker

variable {X Y : Space} {E F G E' F' : VB X} {p : Point X}

/-! ## Duality -/

theorem dual_dual (E : VB X) : E.dual.dual = E := rfl

theorem IsMatAt.transpose {M : Matrix F.ι E.ι (Val X)} (h : IsMatAt E F p M) :
    IsMatAt F.dual E.dual p Mᵀ := by
  change MatReg p ((E.frame p).valᵀ * Mᵀ * ((F.frame p)⁻¹).valᵀ)
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc]
  exact fun i j => h j i

namespace Hom

def dual (f : E ⟶ᵥ F) : F.dual ⟶ᵥ E.dual :=
  IsMat.hom fun p => (f.isMat p).transpose

@[simp] theorem dual_mat (f : E ⟶ᵥ F) : f.dual.mat = f.matᵀ := IsMat.hom_mat _

theorem dual_fiber (f : E ⟶ᵥ F) (p : Point X) :
    f.dual.fiber p = Matrix.toLin' (LinearMap.toMatrix' (f.fiber p))ᵀ := rfl

theorem dual_pull (f : E ⟶ᵥ F) (k : AG.Hom Y X) : f.dual.pull k = (f.pull k).dual := rfl

theorem dual_dual (f : E ⟶ᵥ F) : f.dual.dual = f := by
  apply mat_injective
  rw [dual_mat, dual_mat, Matrix.transpose_transpose]
  rfl

@[simp] theorem id_dual (E : VB X) : E.id.dual = E.dual.id := by
  apply mat_injective
  rw [dual_mat, id_mat, id_mat, Matrix.transpose_one]

theorem comp_dual (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply mat_injective
  rw [dual_mat, comp_mat, comp_mat, dual_mat, dual_mat, Matrix.transpose_mul]

@[simp] theorem zero_dual : (0 : E ⟶ᵥ F).dual = 0 := by
  apply mat_injective
  rw [dual_mat, zero_mat, zero_mat, Matrix.transpose_zero]

@[simp] theorem add_dual (f g : E ⟶ᵥ F) : (f + g).dual = f.dual + g.dual := by
  apply mat_injective
  rw [dual_mat, add_mat, add_mat, dual_mat, dual_mat, Matrix.transpose_add]

@[simp] theorem osmul_dual (a : O X) (f : E ⟶ᵥ F) : (a • f).dual = a • f.dual := by
  apply mat_injective
  rw [dual_mat, osmul_mat, osmul_mat, dual_mat, Matrix.transpose_smul]

@[simp] theorem smul_dual {A : Type} [CommRing A] [Over A X] (a : A) (f : E ⟶ᵥ F) :
    (a • f).dual = a • f.dual := osmul_dual (algebraMap A (O X) a) f

def dualEquiv (E F : VB X) : (E ⟶ᵥ F) ≃ₗ[O X] (F.dual ⟶ᵥ E.dual) where
  toFun := dual
  invFun f := f.dual
  left_inv f := f.dual_dual
  right_inv f := f.dual_dual
  map_add' := add_dual
  map_smul' := osmul_dual

@[simp] theorem dualEquiv_apply (f : E ⟶ᵥ F) : dualEquiv E F f = f.dual := rfl

@[simp] theorem neg_dual (f : E ⟶ᵥ F) : (-f).dual = -f.dual :=
  map_neg (dualEquiv E F) _

@[simp] theorem sub_dual (f g : E ⟶ᵥ F) : (f - g).dual = f.dual - g.dual :=
  map_sub (dualEquiv E F) _ _

@[simp] theorem sum_dual {ι : Type*} (I : Finset ι) (f : ι → E ⟶ᵥ F) :
    (∑ i ∈ I, f i).dual = ∑ i ∈ I, (f i).dual :=
  map_sum (dualEquiv E F) _ _

end Hom

namespace Iso

def dual (e : E ≃ᵥ F) : F.dual ≃ᵥ E.dual where
  hom := e.hom.dual
  inv := e.inv.dual
  inv_hom := by rw [← Hom.comp_dual, e.hom_inv, Hom.id_dual]
  hom_inv := by rw [← Hom.comp_dual, e.inv_hom, Hom.id_dual]

@[simp] theorem dual_hom (e : E ≃ᵥ F) : e.dual.hom = e.hom.dual := rfl
@[simp] theorem dual_inv (e : E ≃ᵥ F) : e.dual.inv = e.inv.dual := rfl

theorem dual_pull (e : E ≃ᵥ F) (k : AG.Hom Y X) : e.dual.pull k = (e.pull k).dual := rfl

theorem dual_dual (e : E ≃ᵥ F) : e.dual.dual = e := Iso.ext e.hom.dual_dual

end Iso

theorem tensor_dual (E F : VB X) : (E.tensor F).dual = E.dual.tensor F.dual := rfl

theorem Hom.tensor_dual (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (f.tensor g).dual = f.dual.tensor g.dual := by
  apply Hom.mat_injective
  change (f.tensor g).dual.mat = (f.dual.tensor g.dual).mat
  rw [dual_mat, tensor_mat, tensor_mat, dual_mat, dual_mat]
  rfl

theorem twist_dual (E : VB X) (L : Line X) :
    (E.twist L).dual = E.dual.twist (-L) := rfl

theorem Hom.twist_dual (f : E ⟶ᵥ F) (L : Line X) :
    (f.twist L).dual = f.dual.twist (-L) := rfl

theorem line_dual (L : Line X) : L.vb.dual = (-L).vb := rfl

section
variable (X) (ι : Type) [Fintype ι] [DecidableEq ι]

theorem triv_dual_frame (p) :
    (triv X ι).dual.frame p = (triv X ι).frame p := by
  change dualFrame ((triv X ι).frame p) = _
  rw [triv_frame]
  apply Units.ext
  simp [dualFrame]

theorem triv_dual : (triv X ι).dual = triv X ι :=
  eq_of_frame_eq (triv_dual_frame X ι)

def trivDual : (triv X ι).dual ≃ᵥ triv X ι :=
  isoOfFrameEq (triv_dual_frame X ι)

theorem trivDual_hom_fiber (p) : (trivDual X ι).hom.fiber p = LinearMap.id := rfl
theorem trivDual_inv_fiber (p) : (trivDual X ι).inv.fiber p = LinearMap.id := rfl

theorem unit_dual : (triv X Unit).dual = triv X Unit := rfl

end

def dualFiber (E : VB X) (p : Point X) :
    E.dual.Fiber p ≃ₗ[p.R] (E.Fiber p →ₗ[p.R] p.R) :=
  dotProductEquiv p.R E.ι

theorem dualFiber_apply (E : VB X) (p : Point X) (φ x) :
    dualFiber E p φ x = φ ⬝ᵥ x := rfl

@[simp] theorem Hom.dualFiber_dual (f : E ⟶ᵥ F) (φ x) :
    dualFiber E p (f.dual.fiber p φ) x =
      dualFiber F p φ (f.fiber p x) := by
  rw [dualFiber_apply, dualFiber_apply, dual_fiber, Matrix.toLin'_apply,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]

/-! ## Internal Hom -/

theorem hom_pull (E F : VB X) (k : AG.Hom Y X) :
    (E.hom F).pull k = (E.pull k).hom (F.pull k) := rfl

section
variable {m n m' n' : Type*} {R : Type*} [CommRing R]

/-- Pack matrix as vector in row-major order. -/
def rows : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun M := Mᵀ.vec
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_apply (M : Matrix m n R) (i) : rows M i = M i.1 i.2 := rfl

theorem kronecker_mulVec_rows [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n n' R) (M : Matrix m n R) :
    (A ⊗ₖ Bᵀ) *ᵥ rows M = rows (A * M * B) := by
  change (A ⊗ₖ Bᵀ) *ᵥ Mᵀ.vec = (A * M * B)ᵀ.vec
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

end

theorem coords_hom (M : Matrix F.ι E.ι (Val X)) :
    (E.hom F).coords p (rows M) =
    rows (((F.frame p)⁻¹).val * M * (E.frame p).val) :=
  kronecker_mulVec_rows _ _ _

theorem regAt_hom_iff (M : Matrix F.ι E.ι (Val X)) :
    (E.hom F).RegAt p (rows M) ↔ IsMatAt E F p M := by
  rw [regAt_iff_coords, coords_hom]
  exact ⟨fun h i j => h (i,j), fun h i => h i.1 i.2⟩

theorem section_hom_iff (M : Matrix F.ι E.ι (Val X)) :
    (E.hom F).Section (rows M) ↔ IsMat E F M :=
  forall_congr' fun _ => regAt_hom_iff M

def homFiber (E F : VB X) (p : Point X) :
    (E.hom F).Fiber p ≃ₗ[p.R] (E.Fiber p →ₗ[p.R] F.Fiber p) :=
  rows.symm ≪≫ₗ (LinearMap.toMatrix').symm

section
variable (E F p)

theorem homFiber_rows (M : Matrix F.ι E.ι p.R) :
    homFiber E F p (rows M) = Matrix.toLin' M := rfl

theorem homFiber_apply (v x) :
    homFiber E F p v x = rows.symm v *ᵥ x := rfl

theorem homFiber_symm (f) :
    (homFiber E F p).symm f = rows (LinearMap.toMatrix' f) := rfl

@[simp] theorem homFiber_tmul (y φ x) :
    homFiber E F p (tmul F E.dual p y φ) x =
      dualFiber E p φ x • y := by
  rw [homFiber_apply, dualFiber_apply]
  funext i
  change (∑ j, y i * φ j * x j) = (φ ⬝ᵥ x) * y i
  rw [mul_comm, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

end

theorem homFiber_evalRaw_rows (M : Matrix F.ι E.ι (Val X)) :
    homFiber E F p (evalRaw p (rows M)) = Matrix.toLin' (M.map (Val.eval p.x)) := rfl

/-- Act fiberwise by the section (on raw sections). -/
def homAct (E F : VB X) (v : (E.hom F).Raw) (s : E.Raw) : F.Raw :=
  pack (fun p => homFiber E F p (evalRaw p v) (evalRaw p s))

@[simp] theorem evalRaw_homAct (v : (E.hom F).Raw) (s : E.Raw) :
    evalRaw p (homAct E F v s) = homFiber E F p (evalRaw p v) (evalRaw p s) := rfl

theorem homAct_rows (M : Matrix F.ι E.ι (Val X)) (s : E.Raw) :
    homAct E F (rows M) s = M *ᵥ s :=
  raw_ext fun _ => by
    rw [evalRaw_homAct, homFiber_evalRaw_rows, Matrix.toLin'_apply, evalRaw_mulVec]

theorem regAt_homAct_iff (v : (E.hom F).Raw) :
    (E.hom F).RegAt p v ↔ ∀ s, E.RegAt p s → F.RegAt p (homAct E F v s) := by
  obtain ⟨M, rfl⟩ := rows.surjective v
  simp only [homAct_rows, regAt_hom_iff]
  exact ⟨fun h _ => h.mulVec, fun h => isMatAt_of_vec fun i => h _ (regAt_vec E p i)⟩

theorem RegAt.homAct {v : (E.hom F).Raw} (hv : (E.hom F).RegAt p v)
    {s} (hs : E.RegAt p s) : F.RegAt p (homAct E F v s) :=
  (regAt_homAct_iff v).mp hv s hs

namespace Hom

def toSection (f : E ⟶ᵥ F) : (E.hom F).Γ :=
  ⟨rows f.mat, (section_hom_iff f.mat).mpr f.isMat⟩

theorem toSection_val (f : E ⟶ᵥ F) :
    f.toSection.val = rows f.mat := rfl

theorem toSection_apply (f : E ⟶ᵥ F) (i j) :
    f.toSection.val (i,j) = f.mat i j := rfl

theorem pull_toSection (f : E ⟶ᵥ F) (k : AG.Hom Y X) :
    (f.pull k).toSection = (E.hom F).Γpull k f.toSection := rfl

@[simp] theorem homFiber_eval_toSection (f : E ⟶ᵥ F) :
    homFiber E F p ((E.hom F).eval p f.toSection) = f.fiber p := by
  rw [eval_apply, toSection_val, homFiber_evalRaw_rows, mat_eval, Matrix.toLin'_toMatrix']

def ofSection (v : (E.hom F).Γ) : E ⟶ᵥ F :=
  ((section_hom_iff (E:=E) (rows.symm v.val)).mp v.isSection).hom

theorem ofSection_mat (v : (E.hom F).Γ) :
    (ofSection v).mat = rows.symm v.val := IsMat.hom_mat _

theorem ofSection_fiber (v : (E.hom F).Γ) :
    (ofSection v).fiber p = homFiber E F p ((E.hom F).eval p v) := rfl

theorem ofSection_pull (v : (E.hom F).Γ) (k : AG.Hom Y X) :
    (ofSection v).pull k =
      ofSection (E := E.pull k) (F := F.pull k) ((E.hom F).Γpull k v) := rfl

@[simp] theorem ofSection_toSection (f : E ⟶ᵥ F) : ofSection f.toSection = f := by
  apply mat_injective
  rw [ofSection_mat, toSection_val, LinearEquiv.symm_apply_apply]

@[simp] theorem toSection_ofSection (v : (E.hom F).Γ) : (ofSection v).toSection = v := by
  apply Subtype.ext
  rw [toSection_val, ofSection_mat, LinearEquiv.apply_symm_apply]

@[simp] theorem add_toSection (f g : E ⟶ᵥ F) :
    (f + g).toSection = f.toSection + g.toSection := by
  apply Subtype.ext
  rw [toSection_val, add_mat]
  rfl

@[simp] theorem osmul_toSection (a : O X) (f : E ⟶ᵥ F) :
    (a • f).toSection = a • f.toSection := by
  apply Subtype.ext
  rw [toSection_val, osmul_mat]
  rfl

end Hom

def homEquiv (E F : VB X) : (E ⟶ᵥ F) ≃ₗ[O X] (E.hom F).Γ where
  toFun := Hom.toSection
  invFun := Hom.ofSection
  left_inv := Hom.ofSection_toSection
  right_inv := Hom.toSection_ofSection
  map_add' := Hom.add_toSection
  map_smul' := Hom.osmul_toSection

@[simp] theorem homEquiv_apply (f : E ⟶ᵥ F) :
    homEquiv E F f = f.toSection := rfl

@[simp] theorem homEquiv_symm_apply (v : (E.hom F).Γ) :
    (homEquiv E F).symm v = Hom.ofSection v := rfl

namespace Hom

def hom (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') :
    E.hom F ⟶ᵥ E'.hom F' :=
  g.tensor f.dual

theorem hom_pull (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (k : AG.Hom Y X) :
    (f.hom g).pull k = (f.pull k).hom (g.pull k) := rfl

theorem hom_mat (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') :
    (f.hom g).mat = g.mat ⊗ₖ f.matᵀ := by
  change (g.tensor f.dual).mat = _
  rw [tensor_mat, dual_mat]

theorem hom_act_rows (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (M : Matrix F.ι E.ι (Val X)) :
    (f.hom g).act (rows M) = rows (g.mat * M * f.mat) := by
  rw [act_eq, hom_mat, kronecker_mulVec_rows]

theorem hom_tmul (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (y φ) :
    (f.hom g).fiber p (tmul F E.dual p y φ) =
      tmul F' E'.dual p (g.fiber p y) (f.dual.fiber p φ) :=
  g.tensor_tmul f.dual y φ

@[simp] theorem homFiber_hom (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (v x) :
    homFiber E' F' p ((f.hom g).fiber p v) x =
      g.fiber p (homFiber E F p v (f.fiber p x)) := by
  induction v using tensor_induction F E.dual p with
  | tmul y φ => simp [hom_tmul]
  | add v w h k => simp only [map_add, LinearMap.add_apply, h, k]

@[simp] theorem id_hom_id (E F : VB X) :
    E.id.hom F.id = (E.hom F).id := by
  change F.id.tensor E.id.dual = (F.tensor E.dual).id
  rw [id_dual, id_tensor_id]

theorem hom_comp_hom {E'' F'' : VB X}
    (f' : E'' ⟶ᵥ E') (g' : F' ⟶ᵥ F'') (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') :
    (f'.hom g').comp (f.hom g) = (f.comp f').hom (g'.comp g) := by
  change (g'.tensor f'.dual).comp (g.tensor f.dual) =
    (g'.comp g).tensor (f.comp f').dual
  rw [tensor_comp_tensor, comp_dual]

@[simp] theorem hom_Γ_toSection (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (h : E ⟶ᵥ F) :
    (f.hom g).Γ h.toSection = (g.comp (h.comp f)).toSection := by
  apply Subtype.ext
  rw [Γ_val, toSection_val, hom_act_rows, toSection_val, comp_mat, comp_mat,
    Matrix.mul_assoc]

@[simp] theorem ofSection_hom_Γ (f : E' ⟶ᵥ E) (g : F ⟶ᵥ F') (v : (E.hom F).Γ) :
    ofSection ((f.hom g).Γ v) = g.comp ((ofSection v).comp f) := by
  rw [← toSection_ofSection v, hom_Γ_toSection, ofSection_toSection, ofSection_toSection]

end Hom

def Iso.homCongr (e : E ≃ᵥ E') (f : F ≃ᵥ F') :
    E.hom F ≃ᵥ E'.hom F' :=
  f.tensor e.symm.dual

@[simp] theorem Iso.homCongr_hom (e : E ≃ᵥ E') (f : F ≃ᵥ F') :
    (e.homCongr f).hom = e.inv.hom f.hom := rfl

@[simp] theorem Iso.homCongr_inv (e : E ≃ᵥ E') (f : F ≃ᵥ F') :
    (e.homCongr f).inv = e.hom.hom f.inv := rfl

theorem Hom.ext_hom {f g : G ⟶ᵥ E.hom F}
    (h : ∀ q z x, homFiber E F q (f.fiber q z) x = homFiber E F q (g.fiber q z) x) : f = g :=
  Hom.ext fun q => LinearMap.ext fun z =>
    (homFiber E F q).injective (LinearMap.ext (h q z))

/-! ## Trace -/

section
variable (E)

/-- Fiberwise trace on the endomorphism bundle. -/
def traceRaw : (E.hom E).RawLin (triv X Unit) :=
  fun _ =>
    { toFun := fun v _ => ∑ i : E.ι, v (i,i)
      map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => (Finset.mul_sum ..).symm }

theorem traceRaw_apply (v) :
    traceRaw E p v () = ∑ i : E.ι, v (i,i) := rfl

theorem traceRaw_act_rows (M : Matrix E.ι E.ι (Val X)) :
    rawAct (traceRaw E) (rows M) () = M.trace := by
  ext R x
  exact (map_sum (Val.eval x) (fun i => M i i) Finset.univ).symm

theorem IsMatAt.trace {E : VB X} {M : Matrix E.ι E.ι (Val X)}
    (h : IsMatAt E E p M) : AG.RegAt p M.trace := by
  have h' : AG.RegAt p (((E.frame p)⁻¹).val * M * (E.frame p).val).trace := by
    exact regAt_sum_aux fun i => h i i
  rwa [Matrix.trace_mul_cycle, Units.mul_inv, one_mul] at h'

def trace : E.hom E ⟶ᵥ triv X Unit :=
  Hom.ofAct (traceRaw E) fun q v hv => by
    obtain ⟨M, rfl⟩ := rows.surjective v
    rw [regAt_hom_iff] at hv
    rw [triv_regAt]
    rintro ⟨⟩
    rw [traceRaw_act_rows]
    exact hv.trace

theorem trace_fiber (v) :
    E.trace.fiber p v () = ∑ i : E.ι, v (i,i) := rfl

theorem trace_fiber_symm (f) :
    E.trace.fiber p ((homFiber E E p).symm f) () =
      (LinearMap.toMatrix' f).trace := rfl

theorem trace_fiber_eq (v) :
    E.trace.fiber p v () = (LinearMap.toMatrix' (homFiber E E p v)).trace := by
  rw [← trace_fiber_symm, LinearEquiv.symm_apply_apply]

theorem trace_pull (k : AG.Hom Y X) :
    E.trace.pull k = (E.pull k).trace := rfl

theorem trace_act_rows (M : Matrix E.ι E.ι (Val X)) :
    E.trace.act (rows M) () = M.trace :=
  traceRaw_act_rows E M

@[simp] theorem trace_tmul (x φ) :
    E.trace.fiber p (tmul E E.dual p x φ) () =
      dualFiber E p φ x :=
  dotProduct_comm x φ

theorem trace_dual :
    E.dual.trace = E.trace.comp (tensorComm E.dual E).hom := rfl

end

theorem trace_natural (f : E ⟶ᵥ F) :
    E.trace.comp (f.hom E.id) = F.trace.comp (F.id.hom f) := by
  refine Hom.ext fun q => tensor_ext E F.dual q fun x φ => funext ?_
  rintro ⟨⟩
  change E.trace.fiber q ((f.hom E.id).fiber q (tmul E F.dual q x φ)) () =
    F.trace.fiber q ((F.id.hom f).fiber q (tmul E F.dual q x φ)) ()
  simp [Hom.hom_tmul]

namespace Hom

def trace (f : E ⟶ᵥ E) : O X :=
  ⟨f.mat.trace, reg_iff_regAt.mpr fun p => (f.isMat p).trace⟩

theorem trace_val (f : E ⟶ᵥ E) : f.trace.val = f.mat.trace := rfl

theorem trace_Γ (f : E ⟶ᵥ E) :
    (E.trace.Γ f.toSection).val () = f.trace.val := by
  rw [Γ_val, toSection_val, trace_act_rows, trace_val]

theorem trace_comp_comm (f : E ⟶ᵥ F) (g : F ⟶ᵥ E) :
    (f.comp g).trace = (g.comp f).trace := by
  apply O.ext
  rw [trace_val, trace_val, comp_mat, comp_mat, Matrix.trace_mul_comm]

theorem pull_trace (f : E ⟶ᵥ E) (k : AG.Hom Y X) :
    (f.pull k).trace = k.reg f.trace := by
  apply O.ext
  rw [trace_val, pull_mat]
  exact (map_sum k.val (fun i => f.mat i i) Finset.univ).symm

theorem eval_trace (f : E ⟶ᵥ E) :
    p.eval f.trace = (LinearMap.toMatrix' (f.fiber p)).trace := by
  rw [← mat_eval]
  exact map_sum (Val.eval p.x) (fun i => f.mat i i) Finset.univ

@[simp] theorem id_trace (E : VB X) : E.id.trace = E.rank := by
  apply O.ext
  rw [trace_val, id_mat, Matrix.trace_one]
  exact (map_natCast O.toVal E.rank).symm

@[simp] theorem add_trace (f g : E ⟶ᵥ E) : (f + g).trace = f.trace + g.trace := by
  apply O.ext
  rw [trace_val, add_mat]
  exact Matrix.trace_add ..

@[simp] theorem osmul_trace (a : O X) (f : E ⟶ᵥ E) :
    (a • f).trace = a * f.trace := by
  apply O.ext
  rw [trace_val, osmul_mat]
  exact Matrix.trace_smul ..

def traceLinear (E : VB X) : (E ⟶ᵥ E) →ₗ[O X] O X where
  toFun := trace
  map_add' := add_trace
  map_smul' := osmul_trace

@[simp] theorem zero_trace : (0 : E ⟶ᵥ E).trace = 0 :=
  map_zero (traceLinear E)

@[simp] theorem tensor_trace (f : E ⟶ᵥ E) (g : F ⟶ᵥ F) :
    (f.tensor g).trace = f.trace * g.trace := by
  apply O.ext
  rw [trace_val, tensor_mat]
  exact Matrix.trace_kronecker ..

@[simp] theorem dual_trace (f : E ⟶ᵥ E) : f.dual.trace = f.trace := by
  apply O.ext
  rw [trace_val, trace_val, dual_mat, Matrix.trace_transpose]

@[simp] theorem twist_trace (f : E ⟶ᵥ E) (L : Line X) :
    (f.twist L).trace = f.trace := rfl

end Hom

/-! ## Coevaluation -/

/-- Section corresponding to identity. -/
def coev (E : VB X) : triv X Unit ⟶ᵥ E.hom E :=
  (E.hom E).homΓEquiv.symm E.id.toSection

@[simp] theorem coev_col (E : VB X) :
    E.coev.col () = E.id.toSection :=
  (E.hom E).homΓEquiv.apply_symm_apply _

theorem coev_pull (E : VB X) (k : AG.Hom Y X) :
    E.coev.pull k = (E.pull k).coev := rfl

theorem Hom.unit_fiber (f : triv X Unit ⟶ᵥ E) (x) :
    f.fiber p x = x () • E.eval p (f.col ()) := by
  rw [fiber_eq_sum, Fintype.sum_unique]

@[simp] theorem homFiber_coev (E : VB X) (a) :
    homFiber E E p (E.coev.fiber p a) = a () • LinearMap.id := by
  rw [Hom.unit_fiber, map_smul, coev_col, Hom.homFiber_eval_toSection, id_fiber]

theorem coev_natural (f : E ⟶ᵥ F) :
    (E.id.hom f).comp E.coev = (f.hom F.id).comp F.coev := by
  apply Hom.ext_col
  rintro ⟨⟩
  simp

theorem trace_comp_coev (E : VB X) :
    E.trace.comp E.coev = (E.rank : O X) • (triv X Unit).id := by
  apply Hom.ext_col
  rintro ⟨⟩
  rw [Hom.comp_col, coev_col, Hom.osmul_col]
  apply Subtype.ext
  funext i
  cases i
  rw [Hom.trace_Γ, Hom.id_trace]
  change _ = (E.rank : O X).val * (triv X Unit).id.mat () ()
  rw [id_mat, Matrix.one_apply_eq, mul_one]

end OAI.NumberTheory.BSD.AG.VB
