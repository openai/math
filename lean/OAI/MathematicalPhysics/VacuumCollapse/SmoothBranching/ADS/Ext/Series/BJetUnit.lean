module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Inverse matrix and volume as formal series

The Einstein/density computations of formal restoration (ADS bchirp)
use metric inverse and volume. For practical calculations through a
given degree these can equally well be explicit **polynomial** iterates,
using degree-zero background and inverse/volume as extra inputs.
Here we define those iterates and show that they stabilize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series

set_option autoImplicit false

@[expose] public section
noncomputable section

section

variable {σ R S : Type*} [Finite σ]

/-- Iterates for `(1+δ)⁻¹`. -/
def inv1It [CommRing R] : ℕ → R → R
  | 0, _ => 1
  | k + 1, δ => 1 - δ * inv1It k δ

/-- Positive-degree part of `sqrt1It`. -/
def sqrt1Tail [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 0
  | k + 1, half, δ =>
    let v := sqrt1Tail k half δ
    half * (δ - v * v)

/-- Iterates for `√(1+δ)`. -/
def sqrt1It [CommRing R] (k : ℕ) (half δ : R) : R := 1 + sqrt1Tail k half δ

theorem inv1It_zero [CommRing R] (δ : R) : inv1It 0 δ = 1 := by rw [inv1It]
theorem inv1It_succ [CommRing R] (k : ℕ) (δ : R) :
    inv1It (k+1) δ = 1 - δ * inv1It k δ := by rw [inv1It]

theorem sqrt1Tail_zero [CommRing R] (half δ : R) : sqrt1Tail 0 half δ = 0 :=
  by rw [sqrt1Tail]
theorem sqrt1Tail_succ [CommRing R] (k : ℕ) (half δ : R) :
    sqrt1Tail (k+1) half δ = half * (δ - sqrt1Tail k half δ * sqrt1Tail k half δ) :=
  by rw [sqrt1Tail]

/-- Diagonal limit of a stabilizing sequence. -/
def diagonal (s : ℕ → Series σ R) : Series σ R :=
  ⟨fun n => s n.size n⟩

def Settles (s : ℕ → Series σ R) : Prop :=
  ∀ k, Agree {n | n.size ≤ k} (s k) (s (k+1))

theorem Settles.agree {s : ℕ → Series σ R} (h : Settles s) (k : ℕ) :
    Agree {n | n.size ≤ k} (s k) (diagonal s) := by
  intro n hn
  change n.size ≤ k at hn
  induction k, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (h k hk).symm.trans ih

variable [CommRing R]

/-- Formal inverse of `1+δ`. Use for `δ 0 = 0`. -/
def inv1 (δ : Series σ R) : Series σ R :=
  diagonal (fun k => inv1It k δ)

/-- Formal square root of `1+δ` with head 1. -/
def sqrt1 (half δ : Series σ R) : Series σ R :=
  1 + diagonal (fun k => sqrt1Tail k half δ)

section Inverse

variable {δ : Series σ R}

theorem inv1It_settles (h : δ 0 = 0) : Settles (fun k => inv1It k δ) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := MI.size_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    simp [inv1It, h]
  | succ k ih =>
    dsimp only
    rw [inv1It, inv1It_succ (k+1)]
    exact .sub (.refl _) (ih.mul_succ h fun hn hmn =>
      Nat.le_of_lt_succ (lt_of_lt_of_le (MI.size_lt_size hmn) hn))

theorem inv1It_agree (h : δ 0 = 0) (k : ℕ) :
    Agree {n | n.size ≤ k} (inv1It k δ) (inv1 δ) :=
  (inv1It_settles h).agree k

@[simp] theorem inv1_apply_zero (δ : Series σ R) : inv1 δ 0 = 1 := by
  change inv1It (MI.size (0 : MI σ)) δ 0 = _
  rw [MI.size_zero, inv1It, one_apply_zero]

theorem inv1_fp (h : δ 0 = 0) : inv1 δ = 1 - δ * inv1 δ := by
  apply ext; intro n
  calc
    _ = inv1It (n.size + 1) δ n := (inv1It_agree h _ (Nat.le_succ _)).symm
    _ = _ := by
      rw [inv1It]
      exact (Agree.sub (.refl _) (.mul (MI.down_size _) (.refl _)
        (inv1It_agree h n.size))) (show n.size ≤ n.size from le_rfl)

theorem mul_inv1 (h : δ 0 = 0) : (1 + δ) * inv1 δ = 1 := by
  rw [add_mul, one_mul]
  exact eq_sub_iff_add_eq.mp (inv1_fp h)

theorem isUnit_one_add (h : δ 0 = 0) : IsUnit (1 + δ) :=
  IsUnit.of_mul_eq_one _ (mul_inv1 h)

end Inverse

section Root

variable {δ : Series σ R} (half : Series σ R)

theorem sqrt1Tail_apply_zero (h : δ 0 = 0) (k : ℕ) :
    sqrt1Tail k half δ 0 = 0 := by
  induction k with
  | zero => rw [sqrt1Tail, zero_apply]
  | succ k ih => simp [sqrt1Tail, ih, h]

theorem sqrt1Tail_settles (h : δ 0 = 0) : Settles (fun k => sqrt1Tail k half δ) := by
  intro k
  dsimp only
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := MI.size_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [sqrt1Tail_apply_zero _ h, sqrt1Tail_apply_zero _ h]
  | succ k ih =>
    rw [sqrt1Tail, sqrt1Tail_succ (k+1)]
    refine .mul (MI.down_size _) (.refl _) (.sub (.refl _) ?_)
    have grow {m n : MI σ} (hn : n.size ≤ k + 1) (hmn : m < n) : m.size ≤ k :=
      Nat.le_of_lt_succ (lt_of_lt_of_le (MI.size_lt_size hmn) hn)
    exact .trans (ih.succ_mul (sqrt1Tail_apply_zero _ h _) grow)
      (ih.mul_succ (sqrt1Tail_apply_zero _ h _) grow)

theorem sqrt1It_agree (h : δ 0 = 0) (k : ℕ) :
    Agree {n | n.size ≤ k} (sqrt1It k half δ) (sqrt1 half δ) :=
  .add (.refl _) ((sqrt1Tail_settles half h).agree k)

@[simp] theorem sqrt1_apply_zero (δ : Series σ R) : sqrt1 half δ 0 = 1 := by
  simp [sqrt1, diagonal, sqrt1Tail]

theorem sqrt1_sq (h : δ 0 = 0) (hh : half + half = 1) :
    sqrt1 half δ * sqrt1 half δ = 1 + δ := by
  let v := diagonal (fun k => sqrt1Tail k half δ)
  have hv : v = half * (δ - v * v) := by
    apply ext; intro n
    have e := (sqrt1Tail_settles half h).agree n.size
    calc
      _ = sqrt1Tail (n.size+1) half δ n :=
        ((sqrt1Tail_settles half h).agree _ (Nat.le_succ _)).symm
      _ = _ := by
        rw [sqrt1Tail]
        exact (Agree.mul (MI.down_size _) (.refl _)
            (.sub (.refl _) (.mul (MI.down_size _) e e))) (show n.size ≤ n.size from le_rfl)
  have he : v + v + v * v = δ :=
    eq_sub_iff_add_eq.mp <| calc
      v + v = (half + half) * (δ - v * v) := by rw [add_mul, ← hv]
      _ = δ - v * v := by rw [hh, one_mul]
  change (1 + v) * (1 + v) = _
  rw [add_mul, one_mul, mul_add, mul_one, add_assoc 1, ← add_assoc v, he]

end Root

section Units

variable {x y p : Series σ R}

/-- Invert around any supplied approximate inverse `p`, exact in degree zero. -/
theorem normalized_inv (h : p 0 * x 0 = 1) :
    (p * inv1 (p * x - 1)) * x = 1 := by
  have hd : (p * x - 1) 0 = 0 := by rw [sub_apply, mul_apply_zero, h, one_apply_zero, sub_self]
  have he := mul_inv1 hd
  rw [add_sub_cancel] at he -- 1 + (t - 1)
  rwa [mul_right_comm]

theorem isUnit_iff : IsUnit x ↔ IsUnit (x 0) := by
  refine ⟨fun h => h.map head, fun h => ?_⟩
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp h
  have hc : C r (0 : MI σ) * x 0 = 1 := by rw [C_zero, mul_comm, hr]
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (normalized_inv hc))

theorem Agree.cancel_unit {D : Set (MI σ)} (d : MI.Down D)
    (hp : IsUnit (p 0)) (h : Agree D (x * p) (y * p)) : Agree D x y := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (isUnit_iff.mpr hp)
  have e := Agree.mul d h (.refl u)
  rwa [mul_assoc, mul_assoc, hu, mul_one, mul_one] at e

theorem Agree.of_square {D : Set (MI σ)} (d : MI.Down D)
    (h : Agree D (x * x) (y * y)) (hu : IsUnit (x 0 + y 0)) : Agree D x y := by
  apply Agree.cancel_unit (p := x + y) d hu
  rw [mul_add, mul_add, mul_comm y x, add_comm _ (y * y)]
  exact .add h (.refl _)

end Units

/-! ### Metric inverse and volume -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial iterate for metric inverse; `di` is inverse determinant
at the reference metric. -/
def invMIt (k : ℕ) (di : R) (g : Matrix ι ι R) : Matrix ι ι R :=
  (di * inv1It k (di * g.det - 1)) • g.adjugate

/-- Polynomial iterate for volume; `vol0` is volume at the reference. -/
def volMIt (k : ℕ) (half di vol0 : R) (g : Matrix ι ι R) : R :=
  vol0 * sqrt1It k half (di * g.det - 1)

/-- Formal metric inverse. -/
def invM (di : Series σ R) (g : Matrix ι ι (Series σ R)) :
    Matrix ι ι (Series σ R) :=
  (di * inv1 (di * g.det - 1)) • g.adjugate

/-- Formal volume. -/
def volM (half di vol0 : Series σ R) (g : Matrix ι ι (Series σ R)) :
    Series σ R :=
  vol0 * sqrt1 half (di * g.det - 1)

theorem det_zero (g : Matrix ι ι (Series σ R)) :
    g.det 0 = (head.mapMatrix g).det :=
  head.map_det g

theorem invM_zero (di : Series σ R) (g : Matrix ι ι (Series σ R)) (i j : ι) :
    invM di g i j 0 = di 0 * (head.mapMatrix g).adjugate i j := by
  rw [invM, Matrix.smul_apply, smul_eq_mul, mul_apply_zero, mul_apply_zero, inv1_apply_zero,
    mul_one, ← head.map_adjugate g]
  rfl

@[simp] theorem volM_zero (half di vol0 : Series σ R) (g : Matrix ι ι (Series σ R)) :
    volM half di vol0 g 0 = vol0 0 := by
  rw [volM, mul_apply_zero, sqrt1_apply_zero, mul_one]

variable {di : Series σ R} {g : Matrix ι ι (Series σ R)}

theorem invMIt_agree (h : di 0 * g.det 0 = 1) (k : ℕ) (i j : ι) :
    Agree {n | n.size ≤ k} (invMIt k di g i j) (invM di g i j) := by
  have hd : (di * g.det - 1) 0 = 0 := by rw [sub_apply, mul_apply_zero, h, one_apply_zero, sub_self]
  rw [invMIt, invM, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact .mul (MI.down_size _) (.mul (MI.down_size _) (.refl _) (inv1It_agree hd k)) (.refl _)

theorem volMIt_agree (half vol0 : Series σ R) (h : di 0 * g.det 0 = 1) (k : ℕ) :
    Agree {n | n.size ≤ k} (volMIt k half di vol0 g) (volM half di vol0 g) := by
  have hd : (di * g.det - 1) 0 = 0 := by rw [sub_apply, mul_apply_zero, h, one_apply_zero, sub_self]
  rw [volMIt, volM]
  exact .mul (MI.down_size _) (.refl _) (sqrt1It_agree _ hd k)

theorem invM_mul (h : di 0 * g.det 0 = 1) : invM di g * g = 1 := by
  rw [invM, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, normalized_inv h, one_smul]

theorem mul_invM (h : di 0 * g.det 0 = 1) : g * invM di g = 1 := by
  rw [invM, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, normalized_inv h, one_smul]

theorem volM_sq {half vol0 : Series σ R} (h : di 0 * g.det 0 = 1)
    (hh : half + half = 1) :
    volM half di vol0 g * volM half di vol0 g = (vol0 * vol0 * di) * g.det := by
  have hd : (di * g.det - 1) 0 = 0 := by rw [sub_apply, mul_apply_zero, h, one_apply_zero, sub_self]
  rw [volM, mul_mul_mul_comm, sqrt1_sq half hd hh, add_sub_cancel, ← mul_assoc]

theorem volM_sq_neg {half vol0 : Series σ R} (h : di 0 * g.det 0 = 1)
    (hh : half + half = 1) (hv : vol0 * vol0 * di = -1) :
    volM half di vol0 g * volM half di vol0 g = -g.det := by
  rw [volM_sq h hh, hv, neg_one_mul]

/-! ### Mapping coefficients -/

variable [CommRing S] (φ : R →+* S)

theorem map_inv1It (k : ℕ) (δ : R) :
    φ (inv1It k δ) = inv1It k (φ δ) := by
  induction k with
  | zero => rw [inv1It_zero, inv1It_zero, map_one]
  | succ k ih => rw [inv1It_succ, inv1It_succ, map_sub, map_mul, map_one, ih]

theorem map_sqrt1Tail (k : ℕ) (half δ : R) :
    φ (sqrt1Tail k half δ) = sqrt1Tail k (φ half) (φ δ) := by
  induction k with
  | zero => rw [sqrt1Tail_zero, sqrt1Tail_zero, map_zero]
  | succ k ih => rw [sqrt1Tail_succ, sqrt1Tail_succ, map_mul, map_sub, map_mul, ih]

theorem map_sqrt1It (k : ℕ) (half δ : R) :
    φ (sqrt1It k half δ) = sqrt1It k (φ half) (φ δ) := by
  rw [sqrt1It, sqrt1It, map_add, map_one, map_sqrt1Tail]

theorem mapRing_diagonal (s : ℕ → Series σ R) :
    mapRing φ (diagonal s) = diagonal (fun k => mapRing φ (s k)) := rfl

theorem mapRing_inv1 (δ : Series σ R) :
    mapRing φ (inv1 δ) = inv1 (mapRing φ δ) := by
  simp only [inv1, mapRing_diagonal, map_inv1It]

theorem mapRing_sqrt1 (half δ : Series σ R) :
    mapRing φ (sqrt1 half δ) = sqrt1 (mapRing φ half) (mapRing φ δ) := by
  simp only [sqrt1, map_add, map_one, mapRing_diagonal, map_sqrt1Tail]

theorem mapMatrix_smul (r : R) (A : Matrix ι ι R) :
    φ.mapMatrix (r • A) = φ r • φ.mapMatrix A :=
  Matrix.ext fun i j => map_mul φ r (A i j)

theorem map_invMIt (k : ℕ) (di : R) (g : Matrix ι ι R) :
    φ.mapMatrix (invMIt k di g) = invMIt k (φ di) (φ.mapMatrix g) := by
  rw [invMIt, invMIt, mapMatrix_smul, map_mul, map_inv1It, map_sub, map_mul, map_one,
    φ.map_det g, φ.map_adjugate g]

theorem map_volMIt (k : ℕ) (half di vol0 : R) (g : Matrix ι ι R) :
    φ (volMIt k half di vol0 g) = volMIt k (φ half) (φ di) (φ vol0) (φ.mapMatrix g) := by
  rw [volMIt, volMIt, map_mul, map_sqrt1It, map_sub, map_mul, map_one, φ.map_det g]

theorem mapRing_invM (di : Series σ R) (g : Matrix ι ι (Series σ R)) :
    (mapRing φ).mapMatrix (invM di g) = invM (mapRing φ di) ((mapRing φ).mapMatrix g) := by
  rw [invM, invM, mapMatrix_smul, map_mul, mapRing_inv1, map_sub, map_mul, map_one,
    (mapRing φ).map_det g, (mapRing φ).map_adjugate g]

theorem mapRing_volM (half di vol0 : Series σ R) (g : Matrix ι ι (Series σ R)) :
    mapRing φ (volM half di vol0 g) =
      volM (mapRing φ half) (mapRing φ di) (mapRing φ vol0) ((mapRing φ).mapMatrix g) := by
  rw [volM, volM, map_mul, mapRing_sqrt1, map_sub, map_mul, map_one, (mapRing φ).map_det g]

end

/-! ### Interchanging series with matrices -/

variable {σ R m n : Type*}

/-- From a matrix of series to a series of matrices. -/
def mat (g : Matrix m n (Series σ R)) : Series σ (Matrix m n R) :=
  ⟨fun d => Matrix.of fun i j => g i j d⟩

/-- From a series of matrices to a matrix of series. -/
def unmat (f : Series σ (Matrix m n R)) : Matrix m n (Series σ R) :=
  Matrix.of fun i j => ⟨fun d => f d i j⟩

@[simp] theorem mat_apply (g : Matrix m n (Series σ R)) (d i j) :
    mat g d i j = g i j d := rfl

@[simp] theorem unmat_apply (f : Series σ (Matrix m n R)) (i j d) :
    unmat f i j d = f d i j := rfl

@[simp] theorem mat_unmat (f : Series σ (Matrix m n R)) : mat (unmat f) = f := rfl

@[simp] theorem unmat_mat (g : Matrix m n (Series σ R)) : unmat (mat g) = g := rfl

theorem mat_add [Add R] (g h : Matrix m n (Series σ R)) :
    mat (g + h) = mat g + mat h := rfl

theorem unmat_add [Add R] (f h : Series σ (Matrix m n R)) :
    unmat (f + h) = unmat f + unmat h := rfl

variable [Semiring R]

theorem mat_one [DecidableEq n] :
    mat (1 : Matrix n n (Series σ R)) = 1 := by
  apply ext; intro d
  apply Matrix.ext; intro i j
  rw [mat_apply, Matrix.one_apply]
  by_cases h : d = 0
  · rw [h, one_apply_zero, Matrix.one_apply]
    split
    · exact one_apply_zero
    · rfl
  · rw [one_apply_ne h]
    split
    · exact one_apply_ne h
    · rfl

variable [Finite σ] [Fintype n] [DecidableEq n]

theorem mat_mul (g h : Matrix n n (Series σ R)) :
    mat (g * h) = mat g * mat h := by
  apply ext; intro d
  apply Matrix.ext; intro i j
  simp only [mat_apply, Matrix.mul_apply, sum_apply, mul_apply, Matrix.sum_apply]
  exact Finset.sum_comm

def matEquiv : Matrix n n (Series σ R) ≃+* Series σ (Matrix n n R) where
  toFun := mat
  invFun := unmat
  left_inv := unmat_mat
  right_inv := mat_unmat
  map_add' := mat_add
  map_mul' := mat_mul

@[simp] theorem matEquiv_apply (g : Matrix n n (Series σ R)) :
    matEquiv g = mat g := rfl
@[simp] theorem matEquiv_symm_apply (f : Series σ (Matrix n n R)) :
    matEquiv.symm f = unmat f := rfl

theorem unmat_mul (f h : Series σ (Matrix n n R)) :
    unmat (f * h) = unmat f * unmat h :=
  map_mul matEquiv.symm f h

theorem unmat_C (r : Matrix n n R) :
    unmat (C (σ := σ) r) = C.mapMatrix r := by
  apply Matrix.ext; intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  apply ext; intro d
  classical
  rw [unmat_apply, C_apply, C_apply]
  split <;> rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series
