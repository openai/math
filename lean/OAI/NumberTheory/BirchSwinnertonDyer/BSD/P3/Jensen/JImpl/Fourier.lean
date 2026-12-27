module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Block DFT -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen.JImpl

open Vol

open Vol.Ban Filter
open scoped ENNReal Topology

set_option autoImplicit false

variable {P : Probe}

variable {m n t : ℕ}

def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma norm_ζ (hn : 0 < n) : ‖ζ n‖ = 1 := (Complex.isPrimitiveRoot_exp n hn.ne').norm'_eq_one hn.ne'

def sample (u : ℂ) (j : Fin n) := ζ n ^ j.val * u

/-- Fourier grid: split total length `m` into `t` blocks of length `n`,
evaluated at a rotated grid on the unit circle. -/
structure Grid (m n t : ℕ) where
  split : t * n = m
  pos : 0 < n
  u : ℂ
  norm_u : ‖u‖ = 1

namespace Grid

variable (S : Grid m n t)

def e : Fin t × Fin n ≃ Fin m := finProdFinEquiv.trans (finCongr S.split)

lemma val_e (x : Fin t × Fin n) :
    (S.e x).val = x.2.val + n * x.1.val := rfl

@[simp] lemma norm_sample (j : Fin n) : ‖sample S.u j‖ = 1 := by
  simp [sample, norm_ζ S.pos, S.norm_u]

lemma sample_ne (j : Fin n) : sample S.u j ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

lemma sample_pow (j : Fin n) : sample S.u j ^ n = S.u ^ n := by
  rw [sample, mul_pow, pow_right_comm, ζ, (Complex.isPrimitiveRoot_exp n S.pos.ne').pow_eq_one]
  simp

lemma inj : Function.Injective (sample (n := n) S.u) := fun i j h ↦
  Fin.ext ((Complex.isPrimitiveRoot_exp n S.pos.ne').pow_inj i.isLt j.isLt
    (mul_right_cancel₀ (show S.u ≠ 0 from norm_ne_zero_iff.mp (by rw [S.norm_u]; simp)) h))

def mat : Matrix (Fin t × Fin n) (Fin m) ℂ :=
  Matrix.of fun j i ↦ if (S.e.symm i).1 = j.1 then sample S.u j.2 ^ (S.e.symm i).2.val else 0

def back : Matrix (Fin m) (Fin t × Fin n) ℂ :=
  Matrix.of fun i j ↦ if (S.e.symm i).1 = j.1 then
    (sample S.u j.2 ^ (S.e.symm i).2.val)⁻¹ / n else 0

private lemma orth (i j : Fin n) :
    (∑ k : Fin n, sample S.u i ^ k.val * ((sample S.u j ^ k.val)⁻¹ / n)) =
      if i = j then 1 else 0 := by
  have hn := S.pos.ne'
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← div_eq_mul_inv, ← div_pow]
  split
  · subst j
    simp [S.sample_ne, hn]
  · rename_i h
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ _ ^ k), geom_sum_eq, div_pow, S.sample_pow]
    · rw [← S.sample_pow j, div_self (pow_ne_zero _ (S.sample_ne _))]; simp
    · exact fun h' ↦ h (S.inj ((div_eq_one_iff_eq <| S.sample_ne _).mp h'))

lemma mat_back : S.mat * S.back = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply, ← S.e.sum_comp, Fintype.sum_prod_type]
  simp [mat, back, Matrix.one_apply]
  simp only [S.orth, eq_comm (a := b), ite_and]

lemma mat_norm (j : Fin t × Fin n) : ∑ i, ‖S.mat j i‖ = n := by
  rw [← S.e.sum_comp, Fintype.sum_prod_type]
  simp [mat, apply_ite (‖·‖)]

lemma back_norm (i : Fin m) : ∑ j, ‖S.back i j‖ = 1 := by
  rw [Fintype.sum_prod_type]
  simp [back, apply_ite (‖·‖), S.pos.ne']

end Grid

section scalar

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable (X : Ban ℂ P)

abbrev copies (X : Ban ℂ P) (I : Type) [Finite I] :=
  pi (fun _ : I ↦ X)

def act (A : Matrix J I ℂ) : copies X I ⟶ copies X J :=
  liftPi fun j ↦ descPi fun i ↦ A j i • 𝟙 X

@[reassoc] lemma act_entry (A : Matrix J I ℂ) (i : I) (j : J) :
    ι _ i ≫ act X A ≫ π _ j = A j i • 𝟙 X := by
  simp [act]

lemma act_mul (A : Matrix J I ℂ) (B : Matrix K J ℂ) :
    act X (B*A) = act X A ≫ act X B := by
  rw [← Category.id_comp (act X B), ← pi_total]
  refine pi_ext fun k ↦ pi_ext' fun i ↦ ?_
  simp [act_entry, Matrix.mul_apply, Preadditive.sum_comp, Preadditive.comp_sum,
    Finset.sum_smul, smul_smul, mul_comm]

lemma act_one [DecidableEq I] : act X (1 : Matrix I I ℂ) = 𝟙 _ := by
  refine pi_ext fun j ↦ pi_ext' fun i ↦ ?_
  by_cases h : i = j
  · subst i; simp [act_entry]
  · simp [act_entry, h, Ne.symm h]

lemma act_natural (Y : Ban ℂ P) (f : X ⟶ Y) (A : Matrix J I ℂ) :
    mapPi (fun _ ↦ f) ≫ act Y A = act X A ≫ mapPi (fun _ ↦ f) :=
  pi_ext fun j ↦ pi_ext' fun i ↦ by simp [act_entry, act_entry_assoc]

lemma ball_sum {α : Type} {U : P.C} (s : Finset α) {r : α → ℝ} {x : α → X.obj U}
    (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, X.ball (r i) (x i)) :
    X.ball (∑ i ∈ s, r i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Probe.RAb.Part.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact X.gauge.add_mem (hr _) (Finset.sum_nonneg fun i _ ↦ hr i) (hx _) ih

lemma ocost_act [P.Saturated] (A : Matrix J I ℂ) {a : ℝ}
    (h : ∀ j, ∑ i, ‖A j i‖ = Real.exp a) :
    ocost (act X A) a = 0 := by
  rw [act, ocost_liftPi_eq_zero]
  intro j
  rw [ocost_eq_zero_iff_forall]
  intro U x hx
  rw [descPi_apply, ← h j]
  refine ball_sum X _ (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [← action_eq_smul]
  simpa only [mul_one] using! X.gauge.scalar_mem (A j i) (hx i)

end scalar

namespace Grid
variable (S : Grid m n t) (X : Ban ℂ P)

/-- DFT to evaluation coordinates on each block. -/
def U : copies X (Fin m) ≅ copies X (Fin t × Fin n) where
  hom := act X S.mat
  inv := act X S.back
  hom_inv_id := by rw [← act_mul, (Matrix.mul_eq_one_comm_of_equiv S.e).mp S.mat_back, act_one]
  inv_hom_id := by rw [← act_mul, S.mat_back, act_one]

@[reassoc]
lemma U_entry (i : Fin m) (j : Fin t × Fin n) :
    ι _ i ≫ (S.U X).hom ≫ π _ j = S.mat j i • 𝟙 _ := act_entry ..

@[reassoc]
lemma U_natural (Y : Ban ℂ P) (f : X ⟶ Y) :
    mapPi (fun _ ↦ f) ≫ (S.U Y).hom = (S.U X).hom ≫ mapPi (fun _ ↦ f) :=
  act_natural ..

variable [P.Saturated]

lemma ocost_U : ocost (S.U X).hom (Real.log n) = 0 :=
  ocost_act X S.mat (fun j ↦ by rw [S.mat_norm, Real.exp_log (by exact_mod_cast S.pos)])

lemma ocost_inv : ocost (S.U X).inv 0 = 0 :=
  ocost_act X S.back (fun _ ↦ by rw [S.back_norm, Real.exp_zero])

end Grid

end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
