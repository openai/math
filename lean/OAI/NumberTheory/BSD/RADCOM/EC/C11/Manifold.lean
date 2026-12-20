module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Tor
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace

/-! The auxiliary elliptic curve and its powers. Affine maps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

abbrev M : Space KB := Curve.aux.X KB
abbrev mp (I : Type) : Space KB := pi fun _ : I => M
abbrev surf : Space KB := mp (Fin 2)
abbrev testKB : LR KB := LR.self KB

abbrev theta : Line M := Curve.aux.theta KB

/-- Kummer coordinate sections. -/
def kum : Fin 2 → M.Fn :=
  ![Curve.aux.sx KB, Curve.aux.sz KB ^ 2]

lemma kum_mem (i : Fin 2) : kum i ∈ (2 • theta).sects := by
  fin_cases i
  · exact Curve.aux.sx_mem KB
  · exact Line.pow_mem (Curve.aux.sz_mem KB) _

section Axis

def axis (i : I) : mp I ⟶ M := proj _ i
def axes (x : I → (X ⟶ M)) : X ⟶ mp I := Hom.pi x
def rename (f : I → J) : mp J ⟶ mp I := axes (fun i => axis (f i))

@[simp] lemma axis_apply (i : I) (x : mp I R) : axis i x = x i := rfl
@[simp] lemma axes_apply (x : I → (X ⟶ M)) (z : X R) (i : I) :
    axes x z i = x i z := rfl
@[simp] lemma rename_apply (f : I → J) (x : mp J R) (i : I) :
    rename f x i = x (f i) := rfl
@[simp] lemma axes_axis (x : I → (X ⟶ M)) (i : I) : axes x ≫ axis i = x i := rfl
@[simp] lemma rename_axis (f : I → J) (i : I) :
    rename f ≫ axis i = axis (f i) := rfl
lemma axes_ext {x y : X ⟶ mp I} (h : ∀ i, x ≫ axis i = y ≫ axis i) : x = y :=
  Hom.ext _ _ fun z => funext fun i => congrArg (fun g => Hom.app g z) (h i)

@[simp] lemma rename_id : rename (id : I → I) = 𝟙 _ := rfl
lemma rename_comp (f : I → J) (g : J → K) :
    rename (g ∘ f) = rename g ≫ rename f := rfl

def renameIso (e : I ≃ J) : mp J ≅ mp I where
  hom := rename e
  inv := rename e.symm
  hom_inv_id := by rw [← rename_comp, Equiv.self_comp_symm, rename_id]
  inv_hom_id := by rw [← rename_comp, Equiv.symm_comp_self, rename_id]

instance (e : I ≃ J) : IsIso (rename e) :=
  inferInstanceAs (IsIso (renameIso e).hom)

lemma additive_axis (i : I) : (axis i).Additive := Hom.Additive.proj
lemma additive_axes [Space.Group X] {x : I → (X ⟶ M)} (h : ∀ i, (x i).Additive) :
    (axes x).Additive := Hom.Additive.pi h
lemma additive_rename (f : I → J) : (rename f).Additive :=
  additive_axes fun _ => additive_axis _

end Axis

section Torsion

def torpt (x : Γ) : M testKB := x.val.toProj
def torspt (a : I → Γ) : mp I testKB := fun i => torpt (a i)

lemma torpt_injective : Function.Injective torpt :=
  (Curve.aux.project KB).injective.comp Subtype.val_injective

lemma torspt_injective : Function.Injective (torspt (I := I)) :=
  fun _ _ h => funext fun i => torpt_injective (congrFun h i)

def tor (x : Γ) : X ⟶ M := X.toPt ≫ Curve.aux.points KB x.val
def tors (a : I → Γ) : X ⟶ mp I := axes fun i => tor (a i)

@[simp] lemma value_tor (x : Γ) : value (tor x) = torpt x :=
  Curve.value_points x.val

@[simp] lemma value_tors (a : I → Γ) : value (tors a) = torspt a :=
  funext fun i => value_tor (a i)

@[simp] lemma torspt_apply (a : I → Γ) (i : I) : torspt a i = torpt (a i) := rfl

@[simp] lemma tors_axis (a : I → Γ) (i : I) :
    tors (X := X) a ≫ axis i = tor (a i) := rfl

lemma tor_apply (x : Γ) (z : X R) :
    tor x z = M.mapOne (Algebra.ofId KB R) (torpt x) := rfl
lemma tor_apply_testKB (x : Γ) (z : X testKB) : tor x z = torpt x := value_tor x

@[simp] lemma tors_apply (a : I → Γ) (z : X R) (i : I) :
    tors a z i = tor (a i) z := rfl
lemma tors_apply_testKB (a : I → Γ) (z : X testKB) : tors a z = torspt a := value_tors a

@[simp] lemma comp_tor (f : Y ⟶ X) (x : Γ) : f ≫ tor x = tor x := rfl
@[simp] lemma comp_tors (f : Y ⟶ X) (a : I → Γ) : f ≫ tors a = tors a := rfl
lemma tors_rename (a : J → Γ) (f : I → J) :
    tors (X := X) a ≫ rename f = tors (a ∘ f) := rfl
lemma rename_torspt (f : I → J) (a : J → Γ) :
    rename f (torspt a) = torspt (a ∘ f) := rfl

@[simp] lemma pull_theta_tor (x : Γ) : theta.pull (tor (X := X) x) = 0 := by
  exact congrArg (fun L => Line.pull L X.toPt) (Curve.theta_pt (Curve.aux.points KB x.val))

def torAddHom (X : Space KB) : Γ →+ (X ⟶ M) :=
  (precompAddHom M X.toPt).comp
    ((Curve.aux.points KB).toAddMonoidHom.comp Curve.aux.tors.subtype)

def torsAddHom (X : Space KB) (I : Type) : (I → Γ) →+ (X ⟶ mp I) :=
  .mk' tors fun a b => axes_ext fun i => map_add (torAddHom X) (a i) (b i)

def torptAddHom : Γ →+ M testKB :=
  (Curve.aux.project KB).toAddMonoidHom.comp Curve.aux.tors.subtype

def torsptAddHom (I : Type) : (I → Γ) →+ mp I testKB :=
  .mk' torspt fun a b => funext fun i => map_add torptAddHom (a i) (b i)

@[simp] lemma tor_zero : tor (X := X) 0 = 0 :=
  map_zero (torAddHom X)

lemma tor_add (x y : Γ) :
    tor (X := X) (x+y) = tor x + tor y :=
  map_add (torAddHom X) x y

lemma tor_neg (x : Γ) :
    tor (X := X) (-x) = -tor x :=
  map_neg (torAddHom X) x

lemma tor_sub (x y : Γ) :
    tor (X := X) (x-y) = tor x - tor y :=
  map_sub (torAddHom X) x y

lemma tor_nsmul (n : ℕ) (x : Γ) :
    tor (X := X) (n • x) = n • tor x :=
  map_nsmul (torAddHom X) n x

lemma tor_zsmul (n : ℤ) (x : Γ) :
    tor (X := X) (n • x) = n • tor x :=
  map_zsmul (torAddHom X) n x

lemma tor_sum {ι : Type*} (s : Finset ι) (a : ι → Γ) :
    tor (X := X) (∑ i ∈ s, a i) = ∑ i ∈ s, tor (a i) :=
  map_sum (torAddHom X) a s

@[simp] lemma tors_zero : tors (X := X) (I := I) 0 = 0 :=
  map_zero (torsAddHom X I)

lemma tors_add (x y : I → Γ) :
    tors (X := X) (I := I) (x+y) = tors x + tors y :=
  map_add (torsAddHom X I) x y

lemma tors_neg (x : I → Γ) :
    tors (X := X) (I := I) (-x) = -tors x :=
  map_neg (torsAddHom X I) x

lemma tors_sub (x y : I → Γ) :
    tors (X := X) (I := I) (x-y) = tors x - tors y :=
  map_sub (torsAddHom X I) x y

lemma tors_nsmul (n : ℕ) (x : I → Γ) :
    tors (X := X) (I := I) (n • x) = n • tors x :=
  map_nsmul (torsAddHom X I) n x

lemma tors_zsmul (n : ℤ) (x : I → Γ) :
    tors (X := X) (I := I) (n • x) = n • tors x :=
  map_zsmul (torsAddHom X I) n x

lemma tors_sum {ι : Type*} (s : Finset ι) (a : ι → I → Γ) :
    tors (X := X) (I := I) (∑ i ∈ s, a i) = ∑ i ∈ s, tors (a i) :=
  map_sum (torsAddHom X I) a s

@[simp] lemma torpt_zero : torpt 0 = 0 :=
  map_zero torptAddHom

lemma torpt_add (x y : Γ) :
    torpt (x+y) = torpt x + torpt y :=
  map_add torptAddHom x y

lemma torpt_neg (x : Γ) :
    torpt (-x) = -torpt x :=
  map_neg torptAddHom x

lemma torpt_sub (x y : Γ) :
    torpt (x-y) = torpt x - torpt y :=
  map_sub torptAddHom x y

lemma torpt_nsmul (n : ℕ) (x : Γ) :
    torpt (n • x) = n • torpt x :=
  map_nsmul torptAddHom n x

lemma torpt_zsmul (n : ℤ) (x : Γ) :
    torpt (n • x) = n • torpt x :=
  map_zsmul torptAddHom n x

lemma torpt_sum {ι : Type*} (s : Finset ι) (a : ι → Γ) :
    torpt (∑ i ∈ s, a i) = ∑ i ∈ s, torpt (a i) :=
  map_sum torptAddHom a s

@[simp] lemma torspt_zero : torspt (I := I) 0 = 0 :=
  map_zero (torsptAddHom I)

lemma torspt_add (x y : I → Γ) :
    torspt (I := I) (x+y) = torspt x + torspt y :=
  map_add (torsptAddHom I) x y

lemma torspt_neg (x : I → Γ) :
    torspt (I := I) (-x) = -torspt x :=
  map_neg (torsptAddHom I) x

lemma torspt_sub (x y : I → Γ) :
    torspt (I := I) (x-y) = torspt x - torspt y :=
  map_sub (torsptAddHom I) x y

lemma torspt_nsmul (n : ℕ) (x : I → Γ) :
    torspt (I := I) (n • x) = n • torspt x :=
  map_nsmul (torsptAddHom I) n x

lemma torspt_zsmul (n : ℤ) (x : I → Γ) :
    torspt (I := I) (n • x) = n • torspt x :=
  map_zsmul (torsptAddHom I) n x

lemma torspt_sum {ι : Type*} (s : Finset ι) (a : ι → I → Γ) :
    torspt (I := I) (∑ i ∈ s, a i) = ∑ i ∈ s, torspt (a i) :=
  map_sum (torsptAddHom I) a s

end Torsion

section Aff

def stepM (b : Γ) (n : ℤ) : M ⟶ M := tor b + n • 𝟙 _
def path (a : I → Γ) (w : I → ℤ) : M ⟶ mp I := axes fun i => stepM (a i) (w i)
def row [Fintype I] (b : Γ) (v : I → ℤ) : mp I ⟶ M :=
  tor b + ∑ i, v i • axis i
def aff [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) : mp J ⟶ mp I :=
  axes fun i => row (a i) (A i)

def pathT (a : I → Γ) (w : I → ℤ) (x : Γ) : I → Γ := fun i => a i + w i • x
def rowT [Fintype I] (b : Γ) (v : I → ℤ) (x : I → Γ) : Γ :=
  b + ∑ i, v i • x i
def affT [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (x : J → Γ) : I → Γ :=
  fun i => rowT (a i) (A i) x

/-! Coordinates. -/

lemma comp_stepM (x : X ⟶ M) (b : Γ) (n : ℤ) : x ≫ stepM b n = tor b + n • x := rfl

lemma comp_row [Fintype I] (x : X ⟶ mp I) (b : Γ) (v : I → ℤ) :
    x ≫ row b v = tor b + ∑ i, v i • (x ≫ axis i) := by
  simp [row]

@[simp] lemma path_axis (a : I → Γ) (w : I → ℤ) (i : I) :
    path a w ≫ axis i = stepM (a i) (w i) := rfl

@[simp] lemma aff_axis [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (i : I) :
    aff a A ≫ axis i = row (a i) (A i) := rfl

lemma stepM_apply (b : Γ) (n : ℤ) (z : M R) :
    stepM b n z = tor b z + n • z := rfl

lemma row_apply [Fintype I] (b : Γ) (v : I → ℤ) (z : mp I R) :
    row b v z = tor b z + ∑ i, v i • z i := by
  simp [row]

lemma path_apply (a : I → Γ) (w : I → ℤ) (z : M R) (i : I) :
    path a w z i = stepM (a i) (w i) z := rfl

lemma aff_apply [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (z : mp J R) (i : I) :
    aff a A z i = row (a i) (A i) z := rfl

lemma pathT_apply (a : I → Γ) (w : I → ℤ) (x : Γ) (i : I) :
    pathT a w x i = a i + w i • x := rfl

lemma affT_apply [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (x : J → Γ) (i : I) :
    affT a A x i = rowT (a i) (A i) x := rfl

/-! Specials. -/

lemma stepM_zero (b : Γ) : stepM b 0 = tor b := by simp [stepM]

lemma stepM_mul (n : ℤ) : stepM 0 n = n • 𝟙 M := by simp [stepM]

@[simp] lemma stepM_id : stepM 0 1 = 𝟙 M := by simp [stepM_mul]

lemma path_zero (a : I → Γ) : path a 0 = tors a :=
  axes_ext fun i => stepM_zero (a i)

lemma path_rename (a : J → Γ) (w : J → ℤ) (f : I → J) :
    path a w ≫ rename f = path (a ∘ f) (w ∘ f) := rfl

lemma row_zero [Fintype I] (b : Γ) : row (I := I) b 0 = tor b := by simp [row]

lemma row_single [Fintype I] [DecidableEq I] (b : Γ) (i : I) (n : ℤ) :
    row b (Pi.single i n) = axis i ≫ stepM b n := by
  simp [row, Pi.single_apply, ite_smul, comp_stepM]

lemma row_axis [Fintype I] [DecidableEq I] (i : I) :
    row 0 (Pi.single i 1) = axis i := by simp [row_single]

lemma aff_zero [Fintype J] (a : I → Γ) : aff (J := J) a 0 = tors a :=
  axes_ext fun i => row_zero (a i)

lemma aff_rename [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (f : K → I) :
    aff a A ≫ rename f = aff (a ∘ f) (A.submatrix f id) := rfl

lemma aff_mul [Fintype I] [DecidableEq I] (n : ℤ) :
    aff 0 (n • (1 : Matrix I I ℤ)) = n • 𝟙 _ := by
  refine axes_ext fun i => ?_
  have h : (n • (1 : Matrix I I ℤ)) i = Pi.single i n := by
    funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [aff_axis, Pi.zero_apply, h, row_single, stepM_mul, Hom.comp_zsmul,
    (additive_axis i).zsmul_comp, Category.comp_id, Category.id_comp]

@[simp] lemma aff_id [Fintype I] [DecidableEq I] :
    aff 0 (1 : Matrix I I ℤ) = 𝟙 _ := by simpa using aff_mul (I := I) 1

lemma rename_eq_aff [Fintype J] [DecidableEq J] (f : I → J) :
    rename f = aff 0 ((1 : Matrix J J ℤ).submatrix f id) := by
  simpa using aff_rename 0 (1 : Matrix J J ℤ) f

/-! On torsion. -/

lemma tor_stepM (x b : Γ) (n : ℤ) :
    tor (X := X) x ≫ stepM b n = tor (b+n • x) := by
  rw [tor_add, tor_zsmul, comp_stepM]

lemma tors_row [Fintype I] (x : I → Γ) (b : Γ) (v : I → ℤ) :
    tors (X := X) x ≫ row b v = tor (rowT b v x) := by
  simp [comp_row, rowT, tor_add, tor_zsmul, tor_sum]

lemma tor_path (x : Γ) (a : I → Γ) (w : I → ℤ) :
    tor (X := X) x ≫ path a w = tors (pathT a w x) :=
  axes_ext fun i => tor_stepM x (a i) (w i)

lemma tors_aff [Fintype J] (x : J → Γ) (a : I → Γ) (A : Matrix I J ℤ) :
    tors (X := X) x ≫ aff a A = tors (affT a A x) :=
  axes_ext fun i => tors_row x (a i) (A i)

private lemma value_comp (x : pt KB ⟶ X) (f : X ⟶ Y) :
    value (x ≫ f) = f (value x) := rfl

lemma stepM_torpt (b : Γ) (n : ℤ) (x : Γ) :
    stepM b n (torpt x) = torpt (b+n • x) := by
  rw [← value_tor, ← value_comp, tor_stepM, value_tor]

lemma row_torspt [Fintype I] (b : Γ) (v : I → ℤ) (x : I → Γ) :
    row b v (torspt x) = torpt (rowT b v x) := by
  rw [← value_tors, ← value_comp, tors_row, value_tor]

lemma path_torpt (a : I → Γ) (w : I → ℤ) (x : Γ) :
    path a w (torpt x) = torspt (pathT a w x) := by
  rw [← value_tor, ← value_comp, tor_path, value_tors]

lemma aff_torspt [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (x : J → Γ) :
    aff a A (torspt x) = torspt (affT a A x) := by
  rw [← value_tors, ← value_comp, tors_aff, value_tors]

/-! Composition. -/

lemma stepM_stepM (b : Γ) (n : ℤ) (c : Γ) (m : ℤ) :
    stepM b n ≫ stepM c m = stepM (c+m • b) (m*n) := by
  rw [comp_stepM, stepM, smul_add, ← add_assoc, stepM, tor_add, tor_zsmul, mul_smul]

lemma row_stepM [Fintype I] (b : Γ) (v : I → ℤ) (c : Γ) (m : ℤ) :
    row b v ≫ stepM c m = row (c+m • b) (m • v) := by
  rw [comp_stepM]
  simp [row, smul_add, Finset.smul_sum, ← add_assoc, tor_add, tor_zsmul, mul_smul]

lemma stepM_path (b : Γ) (n : ℤ) (a : I → Γ) (w : I → ℤ) :
    stepM b n ≫ path a w = path (pathT a w b) (n • w) := by
  refine axes_ext fun i => ?_
  rw [Category.assoc, path_axis, path_axis, stepM_stepM, pathT_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm n]

lemma row_path [Fintype J] (b : Γ) (v : J → ℤ) (a : I → Γ) (w : I → ℤ) :
    row b v ≫ path a w = aff (pathT a w b) (Matrix.vecMulVec w v) :=
  axes_ext fun i => row_stepM b v (a i) (w i)

lemma path_row [Fintype I] (a : I → Γ) (w : I → ℤ) (b : Γ) (v : I → ℤ) :
    path a w ≫ row b v = stepM (rowT b v a) (dotProduct v w) := by
  simp [comp_row, stepM, rowT, dotProduct, smul_add, tor_add, tor_zsmul, tor_sum,
    Finset.sum_smul, mul_smul, Finset.sum_add_distrib, add_assoc]

lemma aff_row [Fintype I] [Fintype J]
    (a : I → Γ) (A : Matrix I J ℤ) (b : Γ) (v : I → ℤ) :
    aff a A ≫ row b v = row (rowT b v a) (A.vecMul v) := by
  rw [comp_row]
  simp only [aff_axis, row, rowT, Matrix.vecMul, dotProduct, smul_add, tor_add,
    tor_sum, tor_zsmul, Finset.sum_smul, Finset.smul_sum, mul_smul,
    Finset.sum_add_distrib, add_assoc, add_right_inj]
  rw [Finset.sum_comm]

lemma path_aff [Fintype J] (a : J → Γ) (w : J → ℤ)
    (b : I → Γ) (A : Matrix I J ℤ) :
    path a w ≫ aff b A = path (affT b A a) (A.mulVec w) :=
  axes_ext fun i => path_row a w (b i) (A i)

lemma aff_aff [Fintype J] [Fintype K]
    (a : J → Γ) (A : Matrix J K ℤ) (b : I → Γ) (B : Matrix I J ℤ) :
    aff a A ≫ aff b B = aff (affT b B a) (B * A) :=
  axes_ext fun i => aff_row a A (b i) (B i)

lemma stepM_one (b : Γ) : stepM b 1 = translate (tor b) := by
  simp [stepM, translate, add_comm]

instance (b : Γ) : IsIso (stepM b 1) := by rw [stepM_one]; infer_instance

/-! Additivity. -/

lemma additive_stepM (n : ℤ) : (stepM 0 n).Additive := by
  rw [stepM_mul]
  exact Hom.Additive.id.zsmul _

lemma additive_row [Fintype I] (v : I → ℤ) : (row 0 v).Additive := by
  rw [row, tor_zero, zero_add]
  exact Hom.Additive.sum fun i _ => (additive_axis i).zsmul _

lemma additive_path (w : I → ℤ) : (path 0 w).Additive :=
  additive_axes fun i => additive_stepM (w i)

lemma additive_aff [Fintype J] (A : Matrix I J ℤ) : (aff 0 A).Additive :=
  additive_axes fun i => additive_row (A i)

lemma stepM_add (b : Γ) (n : ℤ) (c : Γ) (m : ℤ) :
    stepM (b+c) (n+m) = stepM b n + stepM c m := by
  simp only [stepM, tor_add, add_smul]
  exact add_add_add_comm ..

lemma path_add (a : I → Γ) (w : I → ℤ) (b : I → Γ) (v : I → ℤ) :
    path (a+b) (w+v) = path a w + path b v :=
  axes_ext fun i => stepM_add (a i) (w i) (b i) (v i)

lemma row_add [Fintype I] (b : Γ) (v : I → ℤ) (c : Γ) (w : I → ℤ) :
    row (b+c) (v+w) = row b v + row c w := by
  simp only [row, tor_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma aff_add [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) (b : I → Γ) (B : Matrix I J ℤ) :
    aff (a+b) (A+B) = aff a A + aff b B :=
  axes_ext fun i => row_add (a i) (A i) (b i) (B i)

lemma path_eq (a : I → Γ) (w : I → ℤ) :
    path a w = tors a + path 0 w := by
  rw [← path_zero, ← path_add, add_zero, zero_add]

lemma row_eq [Fintype I] (b : Γ) (v : I → ℤ) :
    row b v = tor b + row 0 v := by
  rw [← row_zero, ← row_add, add_zero, zero_add]

lemma aff_eq [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) :
    aff a A = tors a + aff 0 A := by
  rw [← aff_zero, ← aff_add, add_zero, zero_add]

/-! Composition on torsion. -/

@[simp] lemma pathT_zero (a : I → Γ) (w : I → ℤ) : pathT a w 0 = a := by
  funext i; simp [pathT]

@[simp] lemma rowT_zero [Fintype I] (b : Γ) (v : I → ℤ) : rowT b v 0 = b := by
  simp [rowT]

@[simp] lemma affT_zero [Fintype J] (a : I → Γ) (A : Matrix I J ℤ) : affT a A 0 = a := by
  funext i; simp [affT]

lemma pathT_step (a : I → Γ) (w : I → ℤ) (b : Γ) (n : ℤ) (x : Γ) :
    pathT a w (b + n • x) = pathT (pathT a w b) (n • w) x := by
  apply torspt_injective
  rw [← path_torpt, ← path_torpt, ← stepM_torpt, ← comp_apply, stepM_path]

lemma rowT_pathT [Fintype I] (b : Γ) (v : I → ℤ) (a : I → Γ) (w : I → ℤ) (x : Γ) :
    rowT b v (pathT a w x) = rowT b v a + (dotProduct v w) • x := by
  apply torpt_injective
  rw [← row_torspt, ← path_torpt, ← comp_apply, path_row, stepM_torpt]

lemma affT_pathT [Fintype J] (a : I → Γ) (A : Matrix I J ℤ)
    (b : J → Γ) (w : J → ℤ) (x : Γ) :
    affT a A (pathT b w x) = pathT (affT a A b) (A.mulVec w) x :=
  funext fun i => rowT_pathT (a i) (A i) b w x

lemma rowT_affT [Fintype I] [Fintype J] (b : Γ) (v : I → ℤ)
    (a : I → Γ) (A : Matrix I J ℤ) (x : J → Γ) :
    rowT b v (affT a A x) = rowT (rowT b v a) (A.vecMul v) x := by
  apply torpt_injective
  rw [← row_torspt, ← aff_torspt, ← comp_apply, aff_row, row_torspt]

lemma affT_affT [Fintype J] [Fintype K]
    (a : I → Γ) (A : Matrix I J ℤ) (b : J → Γ) (B : Matrix J K ℤ) (x : K → Γ) :
    affT a A (affT b B x) = affT (affT a A b) (A * B) x :=
  funext fun i => rowT_affT (a i) (A i) b B x

lemma zsmul_pathT (n : ℤ) (a : I → Γ) (w : I → ℤ) (x : Γ) :
    n • pathT a w x = pathT (n • a) w (n • x) := by
  funext i; simp [pathT, smul_add, smul_comm n]

lemma nsmul_pathT (n : ℕ) (a : I → Γ) (w : I → ℤ) (x : Γ) :
    n • pathT a w x = pathT (n • a) w (n • x) := by
  simpa using zsmul_pathT n a w x

end Aff

end OAI.NumberTheory.BSD.RADCOM.C11EC
