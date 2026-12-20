module
public import OAI.NumberTheory.BSD.AG.VB.Section

/-!
# Trivial objects, lines, and their maps

`f.scalar` for maps of lines (as VB), extends `Line.hom` of Basic.
`Line.homEquiv`, `Line.ΓEquiv`, `Line.Iso.vb`.
`VB.trivHomEquiv`, `VB.homΓEquiv`, `VB.trivMatrixEquiv`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open scoped Matrix

variable {X Y : Space} {L M N : Line X}

namespace VB.Hom

/-- Scalar of a map of lines. -/
def scalar (f : L.vb ⟶ᵥ M.vb) : Val X := f.mat () ()

theorem section_scalar (f : L.vb ⟶ᵥ M.vb) : (M - L).Section f.scalar :=
  Line.section_mat f

theorem mat_scalar (f : L.vb ⟶ᵥ M.vb) : f.mat = Line.m₁ f.scalar := rfl

theorem scalar_injective : Function.Injective (scalar (L := L) (M := M)) :=
  fun _ _ h => mat_injective (congrArg Line.m₁ h)

@[simp] theorem id_scalar : L.vb.id.scalar = 1 := by
  rw [scalar, id_mat]
  exact Matrix.one_apply_eq _

@[simp] theorem comp_scalar (g : M.vb ⟶ᵥ N.vb) (f : L.vb ⟶ᵥ M.vb) :
    (g.comp f).scalar = g.scalar * f.scalar := by
  rw [scalar, comp_mat, mat_scalar g, mat_scalar f, ← Line.m₁_mul]
  rfl

@[simp] theorem zero_scalar : (0 : L.vb ⟶ᵥ M.vb).scalar = 0 := by
  rw [scalar, zero_mat]; rfl

@[simp] theorem add_scalar (f g : L.vb ⟶ᵥ M.vb) :
    (f + g).scalar = f.scalar + g.scalar := by
  rw [scalar, add_mat]; rfl

@[simp] theorem neg_scalar (f : L.vb ⟶ᵥ M.vb) : (-f).scalar = -f.scalar := by
  rw [scalar, neg_mat]; rfl

@[simp] theorem sub_scalar (f g : L.vb ⟶ᵥ M.vb) :
    (f - g).scalar = f.scalar - g.scalar := by
  rw [scalar, sub_mat]; rfl

@[simp] theorem osmul_scalar (a : O X) (f : L.vb ⟶ᵥ M.vb) :
    (a • f).scalar = a • f.scalar := by
  rw [scalar, osmul_mat]; rfl

@[simp] theorem smul_scalar {A : Type} [CommRing A] [Over A X] (a : A) (f : L.vb ⟶ᵥ M.vb) :
    (a • f).scalar = a • f.scalar := by
  rw [scalar, smul_mat]; rfl

def scalarLinear (L M : Line X) : (L.vb ⟶ᵥ M.vb) →ₗ[O X] Val X where
  toFun := scalar
  map_add' := add_scalar
  map_smul' := osmul_scalar

@[simp] theorem sum_scalar {ι : Type*} (I : Finset ι) (f : ι → L.vb ⟶ᵥ M.vb) :
    (∑ i ∈ I, f i).scalar = ∑ i ∈ I, (f i).scalar :=
  map_sum (scalarLinear L M) f I

theorem pull_scalar (f : L.vb ⟶ᵥ M.vb) (g : AG.Hom Y X) :
    scalar (L := L.pull g) (M := M.pull g) (f.pull g) = g.val f.scalar := rfl

theorem fiber_scalar (f : L.vb ⟶ᵥ M.vb) (p : Point X) (v : L.vb.Fiber p) :
    f.fiber p v () = f.scalar p.x * v () := by
  rw [← LinearMap.toMatrix'_mulVec, ← mat_eval]
  change (∑ i : Unit, f.mat () i p.x * v i) = _
  rw [Fintype.sum_unique]; rfl

theorem act_scalar (f : L.vb ⟶ᵥ M.vb) (s : L.vb.Raw) :
    f.act s () = f.scalar * s () :=
  Val.ext _ _ (fun x => f.fiber_scalar ⟨_, x⟩ (evalRaw _ s))

end VB.Hom

namespace Line

@[simp] theorem hom_scalar {s : Val X} (h : (M - L).Section s) : (hom h).scalar = s := by
  rw [VB.Hom.scalar, hom_mat]; rfl

@[simp] theorem hom_section_scalar (f : L.vb ⟶ᵥ M.vb) : hom f.section_scalar = f :=
  VB.Hom.scalar_injective (hom_scalar _)

def homEquiv (L M : Line X) : (L.vb ⟶ᵥ M.vb) ≃ₗ[O X] (M - L).Γ where
  toFun f := ⟨f.scalar, f.section_scalar⟩
  invFun s := hom s.isSection
  left_inv := hom_section_scalar
  right_inv _ := Subtype.ext (hom_scalar _)
  map_add' _ _ := Subtype.ext (VB.Hom.add_scalar ..)
  map_smul' _ _ := Subtype.ext (VB.Hom.osmul_scalar ..)

@[simp] theorem homEquiv_val (f : L.vb ⟶ᵥ M.vb) : (L.homEquiv M f).val = f.scalar := rfl

@[simp] theorem homEquiv_symm_scalar (s : (M - L).Γ) :
    ((L.homEquiv M).symm s).scalar = s.val :=
  hom_scalar s.isSection

def ΓEquiv (L : Line X) : L.vb.Γ ≃ₗ[O X] L.Γ where
  toFun s := ⟨s.val (), (L.vb_section _).mp s.isSection⟩
  invFun s := ⟨fun _ => s.val, (L.vb_section _).mpr s.isSection⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ΓEquiv_val (s : L.vb.Γ) : (L.ΓEquiv s).val = s.val () := rfl

@[simp] theorem ΓEquiv_symm_val (s : L.Γ) :
    (L.ΓEquiv.symm s).val = fun _ => s.val := rfl

theorem eval_ΓEquiv (p : Point X) (s : L.vb.Γ) :
    L.eval p (L.ΓEquiv s) = L.vb.eval p s () := rfl

def Iso.vb (e : L.Iso M) : L.vb ≃ᵥ M.vb where
  hom := hom e.isSection
  inv := hom e.symm.isSection
  inv_hom := VB.Hom.scalar_injective (by simp)
  hom_inv := VB.Hom.scalar_injective (by simp)

@[simp] theorem Iso.vb_hom_scalar (e : L.Iso M) : e.vb.hom.scalar = e.val :=
  hom_scalar e.isSection

@[simp] theorem Iso.vb_inv_scalar (e : L.Iso M) :
    e.vb.inv.scalar = e.symm.val := hom_scalar e.symm.isSection

theorem Iso.vb_Γ (e : L.Iso M) (s : L.vb.Γ) :
    M.ΓEquiv (e.vb.Γ s) = e.Γ (L.ΓEquiv s) := by
  apply Subtype.ext
  rw [ΓEquiv_val, VB.Iso.Γ_apply, VB.Hom.Γ_val, VB.Hom.act_scalar,
      vb_hom_scalar, Iso.Γ_val, ΓEquiv_val]

end Line

namespace VB

def Iso.line (e : L.vb ≃ᵥ M.vb) : L.Iso M where
  unit := ⟨e.hom.scalar, e.inv.scalar,
    by rw [← Hom.comp_scalar, e.hom_inv, Hom.id_scalar],
    by rw [← Hom.comp_scalar, e.inv_hom, Hom.id_scalar]⟩
  isSection' := e.hom.section_scalar

@[simp] theorem Iso.line_val (e : L.vb ≃ᵥ M.vb) : e.line.val = e.hom.scalar := rfl

@[simp] theorem Iso.line_vb (e : L.vb ≃ᵥ M.vb) : e.line.vb = e :=
  Iso.ext (Hom.scalar_injective e.line.vb_hom_scalar)

@[simp] theorem vb_line (e : L.Iso M) : e.vb.line = e := Line.Iso.ext e.vb_hom_scalar

/-! ## Trivial source -/

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {E F : VB X} {p : Point X}

theorem triv_regAt (s : (triv X ι).Raw) :
    (triv X ι).RegAt p s ↔ ∀ i, AG.RegAt p (s i) := by
  simp only [RegAt, triv_frame, inv_one, Units.val_one, Matrix.one_mulVec]

theorem triv_section (s : (triv X ι).Raw) :
    (triv X ι).Section s ↔ ∀ i, Reg (s i) := by
  simp only [Section, triv_regAt, reg_iff_regAt]
  exact forall_comm

def trivΓEquiv (X : Space) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (triv X ι).Γ ≃ₗ[O X] (ι → O X) where
  toFun s i := ⟨s.val i, (triv_section _).mp s.isSection i⟩
  invFun a := ⟨fun i => (a i).val, (triv_section _).mpr fun i => (a i).reg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem trivΓEquiv_val (s : (triv X ι).Γ) (i : ι) :
    (trivΓEquiv X ι s i).val = s.val i := rfl

@[simp] theorem trivΓEquiv_symm_val (a : ι → O X) (i : ι) :
    ((trivΓEquiv X ι).symm a).val i = (a i).val := rfl

theorem isMatAt_triv (M : Matrix E.ι ι (Val X)) :
    IsMatAt (triv X ι) E p M ↔ ∀ j, E.RegAt p (fun i => M i j) := by
  rw [IsMatAt, triv_frame, Units.val_one, Matrix.mul_one, MatReg]
  exact forall_comm

theorem isMat_triv (M : Matrix E.ι ι (Val X)) :
    IsMat (triv X ι) E M ↔ ∀ j, E.Section (fun i => M i j) := by
  simp only [IsMat, isMatAt_triv, Section]
  exact forall_comm

def Hom.col (f : triv X ι ⟶ᵥ E) (j : ι) : E.Γ :=
  ⟨fun i => f.mat i j, (isMat_triv _).mp f.isMat j⟩

theorem Hom.col_val (f : triv X ι ⟶ᵥ E) (j : ι) :
    (f.col j).val = fun i => f.mat i j := rfl

theorem Hom.ext_col {f g : triv X ι ⟶ᵥ E} (h : ∀ i, f.col i = g.col i) : f = g :=
  mat_injective (Matrix.ext fun i j => congrArg (fun s => s.val i) (h j))

def ofCols (s : ι → E.Γ) : triv X ι ⟶ᵥ E :=
  ((isMat_triv (Matrix.of fun i j => (s j).val i)).mpr fun j => (s j).isSection).hom

@[simp] theorem ofCols_mat (s : ι → E.Γ) :
    (ofCols s).mat = Matrix.of (fun i j => (s j).val i) := IsMat.hom_mat _

@[simp] theorem ofCols_col (s : ι → E.Γ) (j : ι) : (ofCols s).col j = s j :=
  Subtype.ext (by rw [Hom.col_val, ofCols_mat]; rfl)

@[simp] theorem Hom.ofCols_col (f : triv X ι ⟶ᵥ E) : VB.ofCols f.col = f :=
  ext_col (VB.ofCols_col _)

@[simp] theorem Hom.comp_col (g : E ⟶ᵥ F) (f : triv X ι ⟶ᵥ E) (j : ι) :
    (g.comp f).col j = g.Γ (f.col j) := by
  apply Subtype.ext
  rw [col_val, comp_mat]
  rfl

theorem Hom.pull_col (f : triv X ι ⟶ᵥ E) (g : AG.Hom Y X) (j : ι) :
    col (f.pull g) j = E.Γpull g (f.col j) := rfl

@[simp] theorem Hom.add_col (f g : triv X ι ⟶ᵥ E) (j : ι) :
    (f + g).col j = f.col j + g.col j :=
  Subtype.ext (by rw [col_val, add_mat]; rfl)

@[simp] theorem Hom.osmul_col (a : O X) (f : triv X ι ⟶ᵥ E) (j : ι) :
    (a • f).col j = a • f.col j :=
  Subtype.ext (by rw [col_val, osmul_mat]; rfl)

def trivHomEquiv (ι : Type) [Fintype ι] [DecidableEq ι] (E : VB X) :
    (triv X ι ⟶ᵥ E) ≃ₗ[O X] (ι → E.Γ) where
  toFun := Hom.col
  invFun := ofCols
  left_inv := Hom.ofCols_col
  right_inv s := funext (ofCols_col s)
  map_add' f g := funext (Hom.add_col f g)
  map_smul' a f := funext (Hom.osmul_col a f)

@[simp] theorem trivHomEquiv_apply (f : triv X ι ⟶ᵥ E) :
    trivHomEquiv ι E f = f.col := rfl

@[simp] theorem trivHomEquiv_symm_apply (s : ι → E.Γ) :
    (trivHomEquiv ι E).symm s = ofCols s := rfl

def homΓEquiv (E : VB X) : (triv X Unit ⟶ᵥ E) ≃ₗ[O X] E.Γ :=
  (trivHomEquiv Unit E).trans (LinearEquiv.funUnique ..)

@[simp] theorem homΓEquiv_apply (f : triv X Unit ⟶ᵥ E) :
    E.homΓEquiv f = f.col () := rfl

@[simp] theorem homΓEquiv_symm_apply (s : E.Γ) :
    E.homΓEquiv.symm s = ofCols (fun _ => s) := rfl

@[simp] theorem Hom.fiber_single_one (f : triv X ι ⟶ᵥ E) (j : ι) :
    f.fiber p (Pi.single j 1) = E.eval p (f.col j) :=
  funext fun i => (LinearMap.toMatrix'_apply (f.fiber p) i j).symm

theorem Hom.fiber_eq_sum (f : triv X ι ⟶ᵥ E) (v : ι → p.R) :
    f.fiber p v = ∑ j, v j • E.eval p (f.col j) := by
  rw [← LinearMap.toMatrix'_mulVec]
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

theorem ofCols_fiber (s : ι → E.Γ) (v : ι → p.R) :
    (ofCols s).fiber p v = ∑ j, v j • E.eval p (s j) := by
  simp [Hom.fiber_eq_sum]

theorem Hom.Γ_eq_sum (f : triv X ι ⟶ᵥ E) (s : (triv X ι).Γ) :
    f.Γ s = ∑ j, trivΓEquiv X ι s j • f.col j := by
  apply Γ_ext; intro p
  rw [eval_Γ, fiber_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smulₛₗ]
  rfl

/-! ## Trivial source and target -/

def Hom.trivMat (f : triv X ι ⟶ᵥ triv X κ) : Matrix κ ι (O X) :=
  Matrix.of fun i j => trivΓEquiv X κ (f.col j) i

@[simp] theorem Hom.trivMat_val (f : triv X ι ⟶ᵥ triv X κ) (i : κ) (j : ι) :
    (f.trivMat i j).val = f.mat i j := rfl

@[simp] theorem Hom.trivMat_toVal (f : triv X ι ⟶ᵥ triv X κ) :
    f.trivMat.map O.toVal = f.mat := rfl

@[simp] theorem Hom.trivMat_eval (f : triv X ι ⟶ᵥ triv X κ) (p : Point X) :
    f.trivMat.map p.eval = LinearMap.toMatrix' (f.fiber p) := rfl

theorem Hom.trivMat_injective :
    Function.Injective (trivMat (X := X) (ι := ι) (κ := κ)) :=
  fun _ _ h => mat_injective (congrArg (fun M => M.map O.toVal) h)

def ofTrivMat (M : Matrix κ ι (O X)) : triv X ι ⟶ᵥ triv X κ :=
  ofCols (fun j => (trivΓEquiv X κ).symm (fun i => M i j))

@[simp] theorem ofTrivMat_trivMat (M : Matrix κ ι (O X)) :
    (ofTrivMat M).trivMat = M := by
  ext i j : 2
  simp [Hom.trivMat, ofTrivMat]

@[simp] theorem ofTrivMat_mat (M : Matrix κ ι (O X)) :
    (ofTrivMat M).mat = M.map O.toVal := by rw [← Hom.trivMat_toVal, ofTrivMat_trivMat]

@[simp] theorem Hom.ofTrivMat_trivMat (f : triv X ι ⟶ᵥ triv X κ) :
    ofTrivMat f.trivMat = f :=
  trivMat_injective (VB.ofTrivMat_trivMat _)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem trivMat_ext {M N : Matrix κ ι (O X)}
    (h : M.map O.toVal = N.map O.toVal) : M = N :=
  Matrix.ext fun i j => O.ext (congrFun (congrFun h i) j)

@[simp] theorem Hom.add_trivMat (f g : triv X ι ⟶ᵥ triv X κ) :
    (f + g).trivMat = f.trivMat + g.trivMat :=
  trivMat_ext (add_mat f g)

@[simp] theorem Hom.osmul_trivMat (a : O X) (f : triv X ι ⟶ᵥ triv X κ) :
    (a • f).trivMat = a • f.trivMat :=
  trivMat_ext (osmul_mat a f)

@[simp] theorem Hom.comp_trivMat (g : triv X κ ⟶ᵥ triv X μ) (f : triv X ι ⟶ᵥ triv X κ) :
    (g.comp f).trivMat = g.trivMat * f.trivMat :=
  trivMat_ext (by rw [Matrix.map_mul]; exact comp_mat g f)

@[simp] theorem Hom.id_trivMat : (triv X ι).id.trivMat = 1 :=
  trivMat_ext (by simp)

theorem Hom.pull_trivMat (f : triv X ι ⟶ᵥ triv X κ) (g : AG.Hom Y X) :
    trivMat (f.pull g) = f.trivMat.map g.reg := rfl

def trivMatrixEquiv (X : Space) (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    (triv X ι ⟶ᵥ triv X κ) ≃ₗ[O X] Matrix κ ι (O X) where
  toFun := Hom.trivMat
  invFun := ofTrivMat
  left_inv := Hom.ofTrivMat_trivMat
  right_inv := ofTrivMat_trivMat
  map_add' := Hom.add_trivMat
  map_smul' := Hom.osmul_trivMat

@[simp] theorem trivMatrixEquiv_apply (f : triv X ι ⟶ᵥ triv X κ) :
    trivMatrixEquiv X ι κ f = f.trivMat := rfl

@[simp] theorem trivMatrixEquiv_symm_apply (M : Matrix κ ι (O X)) :
    (trivMatrixEquiv X ι κ).symm M = ofTrivMat M := rfl

theorem Hom.trivMat_Γ (f : triv X ι ⟶ᵥ triv X κ) (s : (triv X ι).Γ) :
    trivΓEquiv X κ (f.Γ s) = f.trivMat *ᵥ trivΓEquiv X ι s :=
  funext fun i => O.ext ((O.toVal.map_mulVec f.trivMat (trivΓEquiv X ι s) i).symm)

end VB
end OAI.NumberTheory.BSD.AG
