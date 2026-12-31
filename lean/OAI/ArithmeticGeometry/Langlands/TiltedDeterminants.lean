module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Determinants over the tilted valuation ring

Length in the box metric of a cokernel on a finite sum of tilted integer rings.
Triangularize by clearing one row at a time; the length decomposes by the coordinate
short exact sequence.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

namespace BoxDet

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
  [Algebra (AinfC p) R]
  {n : ℕ}

omit [IsDomain R] in
lemma shear (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (j)
    (h : ∀ i, M 0 j ∣ M 0 i) :
    ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) R,
      P.det = 1 ∧ ∀ i ≠ j, (M * P) 0 i = 0 := by
  choose c hc using h
  let b i := if i = j then 0 else -c i
  let D : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    Matrix.of fun i k ↦ if i = j then b k else 0
  refine ⟨1 + D, ?_, ?_⟩
  · have ent (i) : (1+D) i j = if i = j then 1 else 0 := by
      simp [D, b, Matrix.one_apply]
    have minor : (1+D).submatrix j.succAbove j.succAbove = 1 := by
      ext
      simp [D, Matrix.one_apply, Fin.succAbove_ne]
    rw [Matrix.det_succ_column _ j, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [minor, Matrix.det_one, ent, ite_eq_left rfl, ← two_mul, pow_mul]
      simp
    · intro i _ hi
      rw [ent, ite_eq_right hi, mul_zero, zero_mul]
  · intro i hi
    rw [mul_add, mul_one, Matrix.add_apply, hc i]
    simp [Matrix.mul_apply, D, b, hi]

local notation "A" => AinfC p

variable (p) in
abbrev image (M : Matrix (Fin n) (Fin n) R) :=
  (M.mulVecLin.restrictScalars A).range

variable (v : R → ℝ≥0∞) (v0 : v 0 = ∞) (v1 : v 1 = 0)
  (vm : ∀ a b, v (a * b) = v a + v b)
  (dv : ∀ {a b}, v a ≤ v b → a ∣ b)
  (vcost : ∀ a, boxOut p ⊤ ((Ideal.span {a}).restrictScalars (AinfC p)) = v a)

include v0 v1 vm dv vcost

theorem value (M : Matrix (Fin n) (Fin n) R) :
    boxOut p ⊤ (image p M) = v M.det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, v1]
    exact boxOut_zero (fun x _ ↦ Subsingleton.elim (0 : Fin 0 → R) x ▸ zero_mem _)
  | succ n ih =>
    obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ v (M 0 i)) Finset.univ_nonempty
    obtain ⟨P,hP,hs⟩ := shear M j (fun i ↦ dv (hmin i (Finset.mem_univ _)))
    have eg : image p (M*P) = image p M := by
      have su := Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det P).mpr (hP.symm ▸ isUnit_one))
      ext y
      change (∃ x, (M*P).mulVec x = y) ↔ ∃ x, M.mulVec x = y
      simpa using (su.exists (p := fun x ↦ M.mulVec x = y)).symm
    have ed : (M*P).det = M.det := by rw [Matrix.det_mul, hP, mul_one]
    rw [← eg, ← ed]
    clear eg ed hmin
    generalize M * P = N at hs ⊢
    let a := N 0 j
    let T := N.submatrix Fin.succ j.succAbove
    have vn (k : ℕ) : v ((-1)^k) = 0 := by
      have b : (-1:R)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
      exact (add_eq_zero.mp (by rw [← vm, b, v1])).1
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    swap
    · intro i _ hi
      rw [hs i hi, mul_zero, zero_mul]
    rw [vm, vm, vn, zero_add]
    let r : (Fin (n+1) → R) →ₗ[A] R := LinearMap.proj 0
    have rs : Surjective r := fun y ↦ ⟨fun _ ↦ y, rfl⟩
    have nr (x) : N.mulVec x 0 = a * x j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      intro i _ hi
      rw [hs i hi, zero_mul]
    have e : map r (image p N) = (Ideal.span {a}).restrictScalars A := by
      ext y
      change _ ↔ y ∈ Ideal.span {a}
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨_, nr x⟩
      · rintro ⟨z,rfl⟩
        exact ⟨_, ⟨_, rfl⟩, nr (fun _ ↦ z)⟩
    have eg := boxOut_comap_surjective r rs ⊤ (map r (image p N))
    rw [comap_top, comap_map_eq, sup_comm, e, vcost] at eg
    rw [boxOut_split (show r.ker ≤ ⊤ from le_top), eg]
    change v a + _ = v a + v T.det
    by_cases ha : a = 0
    · rw [ha, v0]; simp
    let u : (Fin n → R) →ₗ[A] (Fin (n+1) → R) :=
      { toFun := @Fin.cons n (fun _ ↦ R) 0
        map_add' := by intros; ext i; cases i using Fin.cases <;> simp
        map_smul' := by intros; ext i; cases i using Fin.cases <;> simp }
    have kr : r.ker = map u ⊤ := by
      ext y
      change y 0 = 0 ↔ _
      constructor
      · exact fun hy ↦ ⟨fun i ↦ y i.succ, trivial,
          funext (Fin.cases hy.symm (fun i ↦ by simp [u]))⟩
      · rintro ⟨x,_,rfl⟩
        rfl
    have q (x : Fin (n+1) → R) (hx : x j = 0) (i : Fin n) :
        N.mulVec x i.succ = T.mulVec (j.removeNth x) i := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ j, hx, mul_zero, zero_add]
      rfl
    have eq : comap u (image p N) = image p T := by
      ext y
      change (∃ x, N.mulVec x = @Fin.cons n (fun _ ↦ R) 0 y) ↔ ∃ z, T.mulVec z = y
      constructor
      · rintro ⟨x,hx⟩
        have h : a * x j = 0 := by rw [← nr, hx]; rfl
        refine ⟨j.removeNth x, funext fun i ↦ ?_⟩
        rw [← q _ ((mul_eq_zero.mp h).resolve_left ha), hx]
        simp
      · rintro ⟨z,rfl⟩
        let x : Fin (n+1) → R := j.insertNth (α := fun _ ↦ R) 0 z
        have hj : x j = 0 := by simp [x]
        refine ⟨x, funext (Fin.cases ?_ ?_)⟩
        · simp [nr, hj]
        · intro i
          rw [q x hj]
          simp [x]
    rw [kr, boxOut_map, eq, ih]

end BoxDet

variable (p : ℕ) [Fact p.Prime]
  [Algebra (AinfC p) (unitBall (Tilt p (Cp p)))]
  {n : ℕ}

local notation "A" => AinfC p
local notation "R" => (unitBall (Tilt p (Cp p)))

theorem boxOut_det (halg : ∀ x : A, algebraMap A R x = x.coeff 0)
    (M : Matrix (Fin n) (Fin n) R) :
    boxOut p ⊤ (M.mulVecLin.restrictScalars A).range =
      if ‖M.det‖ = 0 then ∞ else ENNReal.ofReal (-Real.log ‖M.det‖) := by
  let v (a : R) := if ‖a‖ = 0 then ∞ else ENNReal.ofReal (-Real.log ‖a‖)
  let f := algebraMap A R
  have fs : Surjective f := fun a ↦
    ⟨WittVector.teichmuller p a, (halg _).trans (by simp)⟩
  have vf (x) : v (f x) = boxVal p x := congrArg v (halg x)
  have dv (x y) : f x ∣ f y ↔ boxVal p x ≤ boxVal p y := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := fs z
      rw [← vf y, hz, ← map_mul, vf, boxVal_mul]
      exact le_self_add
    · intro h
      obtain ⟨c,hc⟩ := boxVal_div p h
      rw [boxP_dvd, ← halg, map_sub, sub_eq_zero, map_mul] at hc
      rw [show f y = f c * f x from hc]
      exact dvd_mul_left ..
  apply BoxDet.value v
  · simp [v]
  · simp [v]
  · intro a b
    obtain ⟨x,rfl⟩ := fs a
    obtain ⟨y,rfl⟩ := fs b
    rw [← map_mul, vf, vf, vf, boxVal_mul]
  · intro a b
    obtain ⟨x,rfl⟩ := fs a
    obtain ⟨y,rfl⟩ := fs b
    rw [vf, vf, dv]
    exact id
  · intro a
    obtain ⟨x,rfl⟩ := fs a
    have eq : comap (Algebra.linearMap A R) ((Ideal.span {f x}).restrictScalars A)
        = boxPair (p : A) x := by
      ext y
      change f y ∈ Ideal.span {f x} ↔ _
      rw [Ideal.mem_span_singleton, dv, mem_boxPair_p]
    rw [← boxOut_comap_surjective (Algebra.linearMap A R) fs, comap_top, eq,
      boxOut_pair_p, vf]

theorem boxOut_bracket_id (halg : ∀ x : A, algebraMap A R x = x.coeff 0) (r : ℚ) :
    boxOut p ⊤ ((boxBracket p r • .id : (Fin n → R) →ₗ[A] (Fin n → R)).range) =
      n * ENNReal.ofReal (r * Real.log p) := by
  let M : Matrix (Fin n) (Fin n) R := algebraMap A R (boxBracket p r) • 1
  have h : M.mulVecLin.restrictScalars A =
      (boxBracket p r • .id : (Fin n → R) →ₗ[A] (Fin n → R)) := by
    refine LinearMap.ext fun x ↦ ?_
    change M.mulVec x = boxBracket p r • x
    simp [M, Matrix.smul_mulVec, algebraMap_smul]
  have d : M.det = (boxBracket p r ^ n).coeff 0 := by
    rw [← halg, map_pow]
    unfold M
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [← h, boxOut_det _ halg, d, ← boxVal_boxBracket, ← boxVal_pow]
  rfl

end OAI.ArithmeticGeometry.Langlands
