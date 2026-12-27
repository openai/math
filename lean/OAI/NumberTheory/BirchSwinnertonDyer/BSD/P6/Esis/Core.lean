module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Modular charts, basic conventions

A chart records a full level-D marking and t elliptic fiber coordinates.
We allow all determinants of the marking. The indexing types and functions
below are used across the construction. For the formulas it is convenient
to work with ambient `ℂ` rather than bundled upper half-plane;
usually we impose positive imaginary part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Complex Matrix
open scoped MatrixGroups ContDiff

variable {R : Type*} {D t : ℕ}
abbrev Row (R : Type*) := Fin 2 → R
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Marking labels. -/
abbrev Label (D : ℕ) := GL (Fin 2) (ZMod D)
/-- Determinant-one changes of marking. -/
abbrev Step (D : ℕ) := SpecialLinearGroup (Fin 2) (ZMod D)
/-- Modular group. -/
abbrev Mob := SpecialLinearGroup (Fin 2) ℤ

/-- Entrywise row cast. -/
def rowCast (R : Type*) [Ring R] : Row ℤ →+ Row R where
  toFun x := fun i ↦ ↑(x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Entrywise matrix cast. -/
def matCast (R : Type*) [Ring R] : Mat ℤ →+* Mat R :=
  (Int.castRingHom R).mapMatrix

@[simp] theorem rowCast_apply [Ring R] (v : Row ℤ) (i) :
    rowCast R v i = (v i : R) := rfl

@[simp] theorem matCast_apply [Ring R] (A : Mat ℤ) (i j) :
    matCast R A i j = (A i j : R) := rfl

theorem rowCast_vecMul [Ring R] (v : Row ℤ) (A : Mat ℤ) :
    rowCast R (v ᵥ* A) = rowCast R v ᵥ* matCast R A :=
  funext <| (Int.castRingHom R).map_vecMul A v

@[simp] theorem matCast_row [Ring R] (A : Mat ℤ) (i) :
    matCast R A i = rowCast R (A i) := rfl

@[simp] theorem det_matCast [CommRing R] (A : Mat ℤ) :
    (matCast R A).det = (A.det : R) := ((Int.castRingHom R).map_det A).symm

def red (D : ℕ) : Mob →* Step D :=
  SpecialLinearGroup.map (Int.castRingHom _)

def incl (D : ℕ) : Step D →* Label D := SpecialLinearGroup.toGL

@[simp] theorem coe_red (D : ℕ) (γ : Mob) :
    (red D γ : Mat (ZMod D)) = matCast (ZMod D) γ := rfl

@[simp] theorem coe_incl (g : Step D) :
    (incl D g : Mat (ZMod D)) = g := rfl

/-- Label given by an integral matrix, if determinant prime to D. -/
def label (D : ℕ) (A : Mat ℤ) : Label D := by
  classical
  exact if h : IsUnit (matCast (ZMod D) A) then h.unit else 1

theorem coe_label {A : Mat ℤ} (h : IsUnit (A.det : ZMod D)) :
    (label D A : Mat (ZMod D)) = matCast (ZMod D) A := by
  have hu : IsUnit (matCast (ZMod D) A) := by
    rwa [Matrix.isUnit_iff_isUnit_det, det_matCast]
  rw [label, _root_.dite_eq_left hu]
  exact hu.unit_spec

theorem unit_of_coprime {A : Mat ℤ} {d : ℕ} (e : A.det = d) (h : d.Coprime D) :
    IsUnit (A.det : ZMod D) := by
  rwa [e, Int.cast_natCast, ZMod.isUnit_iff_coprime]

theorem unit_mob (D : ℕ) (γ : Mob) :
    IsUnit ((γ : Mat ℤ).det : ZMod D) := by simp

theorem label_mul {A B : Mat ℤ} (ha : IsUnit (A.det : ZMod D))
    (hb : IsUnit (B.det : ZMod D)) : label D (A * B) = label D A * label D B := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_label, coe_label ha, coe_label hb, map_mul]
  rw [det_mul, Int.cast_mul]
  exact ha.mul hb

@[simp] theorem label_mob (D : ℕ) (γ : Mob) :
    label D γ = incl D (red D γ) := Units.ext (coe_label (unit_mob D γ))

/-! ### Fractional linear maps -/

/-- Row period. -/
def vz (v : Row ℤ) (z : ℂ) : ℂ := (v 0 : ℂ) * z + v 1

/-- Denominator in Möbius transformation. -/
def md (A : Mat ℤ) (z : ℂ) : ℂ := (A 1 0 : ℂ) * z + A 1 1

/-- Möbius transformation. -/
def mz (A : Mat ℤ) (z : ℂ) : ℂ := ((A 0 0 : ℂ) * z + A 0 1) / md A z

variable {A B : Mat ℤ} {z : ℂ}

theorem mz_smul (γ : Mob) (z : UpperHalfPlane) :
    mz γ z = (↑(γ • z) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mz, md]

theorem vz_ne {v : Row ℤ} (hv : v ≠ 0) (hz : 0 < z.im) :
    vz v z ≠ 0 := by
  have h : rowCast ℝ v ≠ 0 := by
    intro h
    refine hv (funext fun i ↦ ?_)
    simpa using congrFun h i
  simpa [vz] using UpperHalfPlane.linear_ne_zero_of_im hz.ne' h

theorem md_ne (hA : 0 < A.det) (hz : 0 < z.im) : md A z ≠ 0 := by
  suffices A 1 ≠ 0 from vz_ne this hz
  intro h
  simp [det_fin_two, h] at hA

theorem mz_im (A : Mat ℤ) (z : ℂ) :
    (mz A z).im = A.det * z.im / normSq (md A z) := by
  simp [mz, md, Complex.div_im, det_fin_two]
  ring

theorem mz_pos (hA : 0 < A.det) (hz : 0 < z.im) : 0 < (mz A z).im := by
  rw [mz_im]
  exact div_pos (mul_pos (by exact_mod_cast hA) hz) (normSq_pos.mpr (md_ne hA hz))

theorem det_pos (γ : Mob) : 0 < (γ : Mat ℤ).det := by simp

theorem vz_vecMul (v : Row ℤ) (hA : 0 < A.det) (hz : 0 < z.im) :
    vz (v ᵥ* A) z = vz v (mz A z) * md A z := by
  simp only [vz, mz]
  field_simp [md_ne hA hz]
  simp [md, vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem md_mul (A : Mat ℤ) (hB : 0 < B.det) (hz : 0 < z.im) :
    md (A * B) z = md A (mz B z) * md B z :=
  vz_vecMul (A 1) hB hz

theorem mz_mul (A : Mat ℤ) (hB : 0 < B.det) (hz : 0 < z.im) :
    mz (A * B) z = mz A (mz B z) := by
  change vz (A 0 ᵥ* B) z / md (A * B) z = _
  rw [vz_vecMul _ hB hz, md_mul _ hB hz, mul_div_mul_right _ _ (md_ne hB hz)]
  rfl

@[simp] theorem md_one (z : ℂ) : md 1 z = 1 := by simp [md]
@[simp] theorem mz_one (z : ℂ) : mz 1 z = z := by simp [mz]

theorem det_adj (A : Mat ℤ) : A.adjugate.det = A.det := by simp [det_adjugate]

theorem mz_scalar {d : ℤ} (hd : d ≠ 0) (z : ℂ) : mz (d • 1) z = z := by
  simp only [mz, md]
  simp [mul_div_cancel_left₀, hd]

theorem mz_adj_mz (hA : 0 < A.det) (hz : 0 < z.im) :
    mz A.adjugate (mz A z) = z := by
  rw [← mz_mul _ hA hz, adjugate_mul, mz_scalar hA.ne']

theorem mz_mz_adj (hA : 0 < A.det) (hz : 0 < z.im) :
    mz A (mz A.adjugate z) = z := by
  rw [← mz_mul _ _ hz, mul_adjugate, mz_scalar hA.ne']
  rwa [det_adj]

theorem mz_inv_mz (γ : Mob) (hz : 0 < z.im) : mz ↑(γ⁻¹) (mz γ z) = z :=
  mz_adj_mz (det_pos γ) hz

theorem mz_analytic (hA : 0 < A.det) (hz : 0 < z.im) :
    AnalyticAt ℂ (mz A) z := by
  unfold mz
  refine .fun_div ?_ ?_ (md_ne hA hz)
  · fun_prop
  · unfold md
    fun_prop

theorem vz_deriv (v : Row ℤ) (z : ℂ) : HasDerivAt (vz v) (v 0) z := by
  unfold vz
  simpa using ((hasDerivAt_id' z).const_mul (v 0 : ℂ)).add_const (v 1 : ℂ)

theorem mz_deriv (hA : 0 < A.det) (hz : 0 < z.im) :
    HasDerivAt (mz A) (A.det / md A z ^ 2) z := by
  convert! (vz_deriv (A 0) _).div (vz_deriv _ _) (md_ne hA hz) using 1
  simp only [md, vz, det_fin_two]
  push_cast
  ring

/-! ### Fiber coordinates -/

abbrev FCoord (t : ℕ) (R : Type*) := (Fin t → R) × (Fin t → R)
abbrev Fiber (t : ℕ) := FCoord t ℝ
/-- Flat coordinates for the charts. -/
abbrev Plane (t : ℕ) := ℂ × Fiber t
/-- Holomorphic coordinates for the charts. -/
abbrev HolPlane (t : ℕ) := ℂ × (Fin t → ℂ)

def row (x : FCoord t R) (j : Fin t) : Row R := ![x.1 j, x.2 j]
def mkF (f : Fin t → Row R) : FCoord t R := (fun j ↦ f j 0, fun j ↦ f j 1)

@[simp] theorem row_zero_idx (x : FCoord t R) (j : Fin t) :
    row x j 0 = x.1 j := rfl
@[simp] theorem row_one_idx (x : FCoord t R) (j : Fin t) :
    row x j 1 = x.2 j := rfl
@[simp] theorem mkF_row (x : FCoord t R) : mkF (row x) = x := rfl
@[simp] theorem row_mkF (f : Fin t → Row R) : row (mkF f) = f := by
  funext j k
  fin_cases k <;> rfl

theorem row_ext {x y : FCoord t R} (h : ∀ j, row x j = row y j) : x = y :=
  congrArg mkF (funext h)

section
variable [Ring R]

@[simp] theorem row_add (x y : FCoord t R) : row (x+y) = row x + row y := by
  funext j k
  fin_cases k <;> rfl

@[simp] theorem row_smul (c : R) (x : FCoord t R) :
    row (c • x) = c • row x := by
  funext j k
  fin_cases k <;> rfl

/-- Right action of matrices on fiber coordinates. -/
def act (A : Mat ℤ) : FCoord t R →ₗ[R] FCoord t R where
  toFun x := mkF (fun j ↦ row x j ᵥ* matCast R A)
  map_add' x y := row_ext fun _ ↦ by simp [add_vecMul]
  map_smul' c x := row_ext fun _ ↦ by simp [smul_vecMul]

@[simp] theorem row_act (A : Mat ℤ) (x : FCoord t R) (j) :
    row (act A x) j = row x j ᵥ* matCast R A :=
  congrFun (row_mkF _) _

theorem act_mul (A B : Mat ℤ) (x : FCoord t R) :
    act (A*B) x = act B (act A x) :=
  row_ext fun _ ↦ by simp [vecMul_vecMul]

@[simp] theorem act_one (x : FCoord t R) : act 1 x = x := row_ext fun _ ↦ by simp

theorem act_fst (A : Mat ℤ) (x : FCoord t R) (j) :
    (act A x).1 j = x.1 j * ↑(A 0 0) + x.2 j * ↑(A 1 0) := by
  rw [← row_zero_idx, row_act]
  simp [vecMul, dotProduct, Fin.sum_univ_two]

theorem act_snd (A : Mat ℤ) (x : FCoord t R) (j) :
    (act A x).2 j = x.1 j * ↑(A 0 1) + x.2 j * ↑(A 1 1) := by
  rw [← row_one_idx, row_act]
  simp [vecMul, dotProduct, Fin.sum_univ_two]

end

def latt : FCoord t ℤ →+ Fiber t where
  toFun x := (fun j ↦ ↑(x.1 j), fun j ↦ ↑(x.2 j))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem latt_fst (x : FCoord t ℤ) (j) :
    (latt x).1 j = ↑(x.1 j) := rfl
@[simp] theorem latt_snd (x : FCoord t ℤ) (j) :
    (latt x).2 j = ↑(x.2 j) := rfl
@[simp] theorem row_latt (x : FCoord t ℤ) (j) :
    row (latt x) j = rowCast ℝ (row x j) := by
  ext k; fin_cases k <;> rfl

theorem latt_act (A : Mat ℤ) (x : FCoord t ℤ) :
    latt (act A x) = act A (latt x) := by
  ext <;> simp [act_fst, act_snd]

theorem latt_injective : Function.Injective (latt (t := t)) := by
  intro x y h
  ext j
  · simpa using congrArg (fun p ↦ p.1 j) h
  · simpa using congrArg (fun p ↦ p.2 j) h

/-! ### Chart transformations -/

def tag (γ : Mob) (M : Label D) : Label D := M * (incl D (red D γ))⁻¹

def move (γ : Mob) (x : Plane t) : Plane t := (mz γ x.1, act ↑(γ⁻¹) x.2)

def addL (n : FCoord t ℤ) (x : Plane t) : Plane t := (x.1, x.2 + latt n)

variable (γ δ : Mob) (M : Label D) (n : FCoord t ℤ) {x : Plane t}

theorem tag_mul : tag (γ * δ) M = tag γ (tag δ M) := by
  simp [tag, mul_assoc]
@[simp] theorem tag_one : tag 1 M = M := by simp [tag]

theorem move_pos (hx : 0 < x.1.im) : 0 < (move γ x).1.im :=
  mz_pos (det_pos γ) hx

theorem move_mul (hx : 0 < x.1.im) :
    move (γ * δ) x = move γ (move δ x) := by
  simp [move, act_mul, mz_mul _ (det_pos δ) hx]

@[simp] theorem move_one (x : Plane t) : move 1 x = x := by simp [move]

theorem addL_add (m : FCoord t ℤ) (x : Plane t) :
    addL (n+m) x = addL n (addL m x) := by
  simp [addL, add_comm, add_left_comm]
@[simp] theorem addL_zero (x : Plane t) : addL 0 x = x := by simp [addL]

theorem move_addL (x : Plane t) :
    move γ (addL n x) = addL (act ↑(γ⁻¹) n) (move γ x) := by
  simp [move, addL, latt_act]

theorem move_smooth (hx : 0 < x.1.im) :
    ContDiffAt ℝ ∞ (move γ) x := by
  refine .prodMk ?_ ?_
  · exact ((mz_analytic (det_pos γ) hx).contDiffAt.restrict_scalars ℝ).comp x contDiffAt_fst
  · exact (act _).toContinuousLinearMap.contDiff.contDiffAt.comp x contDiffAt_snd

theorem addL_smooth : ContDiff ℝ ∞ (addL n) := by
  unfold addL; fun_prop

/-! ### Holomorphic coordinates -/

def toHol (x : Plane t) : HolPlane t :=
  (x.1, fun j ↦ (x.2.1 j : ℂ) * x.1 + x.2.2 j)

def ofHol (y : HolPlane t) : Plane t :=
  (y.1, fun j ↦ (y.2 j).im / y.1.im, fun j ↦ (y.2 j).re - (y.2 j).im / y.1.im * y.1.re)

@[simp] theorem toHol_fst (x : Plane t) : (toHol x).1 = x.1 := rfl
@[simp] theorem ofHol_fst (y : HolPlane t) : (ofHol y).1 = y.1 := rfl

theorem ofHol_toHol (hx : 0 < x.1.im) : ofHol (toHol x) = x := by
  ext <;> simp [toHol, ofHol, hx.ne']

theorem toHol_ofHol {y : HolPlane t} (hy : 0 < y.1.im) : toHol (ofHol y) = y := by
  refine Prod.ext rfl (funext fun j ↦ Complex.ext ?_ ?_)
  all_goals simp only [toHol, ofHol, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  · ring
  · field_simp
    ring

theorem toHol_smooth : ContDiff ℝ ∞ (toHol (t := t)) := by
  unfold toHol
  simp only [← ofRealCLM_apply]
  fun_prop

theorem ofHol_smooth {y : HolPlane t} (hy : 0 < y.1.im) :
    ContDiffAt ℝ ∞ ofHol y := by
  unfold ofHol
  simp only [← reCLM_apply, ← imCLM_apply]
  fun_prop (disch := exact hy.ne')

theorem toHol_addL (x : Plane t) (j) :
    (toHol (addL n x)).2 j = (toHol x).2 j + vz (row n j) x.1 := by
  simp [addL, toHol, vz]
  ring

theorem flat_act (hA : 0 < A.det) (hz : 0 < z.im) (y : Fiber t) (j) :
    (toHol (z, act A y)).2 j = (toHol (mz A z, y)).2 j * md A z := by
  simp only [toHol, act_fst, act_snd, mz]
  push_cast
  field_simp [md_ne hA hz]
  unfold md
  ring

theorem toHol_move (hx : 0 < x.1.im) (j) :
    (toHol (move γ x)).2 j = (toHol x).2 j / md γ x.1 := by
  rw [eq_div_iff (md_ne (det_pos γ) hx)]
  unfold move
  rw [← flat_act (det_pos γ) hx, ← act_mul]
  rw [← SpecialLinearGroup.coe_mul]
  simp

/-! ### Surjectivity onto marking changes -/

/-- First use an integral special linear matrix to make
a given column upper triangular. -/
theorem reduce_col (A : Mat ℤ) :
    ∃ γ : Mob, ((γ : Mat ℤ) * A) 1 0 = 0 := by
  let a := A 0 0
  let c := A 1 0
  by_cases h : 0 < Int.gcd a c
  · obtain ⟨g, u, v, _, hu, ha, hc⟩ := Int.exists_gcd_one' h
    let r := Int.gcdA u v
    let s := Int.gcdB u v
    refine ⟨⟨!![r, s;-v, u], ?_⟩, ?_⟩
    · simp [det_fin_two]
      have he : 1 = u*r+v*s := by simpa [hu] using Int.gcd_eq_gcd_ab u v
      linear_combination -he
    · change (!![r, s;-v, u] * A) 1 0 = 0
      simp [mul_apply, Fin.sum_univ_two]
      change -(v * a) + u * c = 0
      rw [ha, hc]
      ring
  · simp at h
    exact ⟨1, by simpa using h.2⟩

private theorem red_upper (g : Step D) (hc : g 1 0 = 0) :
    ∃ γ, red D γ = g := by
  have he : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, hc, mul_zero, sub_zero] using g.property
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (g 0 0)
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective (g 1 1)
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (g 1 1 * (g 0 1 - 1))
  refine ⟨⟨!![a, a*u+1; a*d-1, (a*d-1)*u+d], ?_⟩, ?_⟩
  · simp [det_fin_two]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hd, hu, he, hc, ← mul_assoc]

theorem matCast_surjective (D : ℕ) : Function.Surjective (matCast (ZMod D)) := by
  intro A
  choose a h using fun i j ↦ ZMod.intCast_surjective (A i j)
  exact ⟨Matrix.of a, Matrix.ext h⟩

theorem red_surjective (D : ℕ) : Function.Surjective (red D) := by
  intro g
  obtain ⟨A, hA⟩ := matCast_surjective D g
  obtain ⟨γ, hγ⟩ := reduce_col A
  have : (red D γ * g) 1 0 = 0 := by
    rw [SpecialLinearGroup.coe_mul, ← hA, coe_red, ← map_mul, matCast_apply, hγ, Int.cast_zero]
  obtain ⟨δ, hδ⟩ := red_upper _ this
  exact ⟨γ⁻¹ * δ, by simp [hδ]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
