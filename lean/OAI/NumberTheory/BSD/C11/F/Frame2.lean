module

public import OAI.NumberTheory.BSD.C11.F.Double
import Mathlib.Tactic.FinCases

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11
open scoped Quaternion

namespace Frame2

@[simps] def std : Frame2 where
  a := ![1,0]
  b := ![0,1]
  i := ![1,0]
  j := ![0,1]
  ai := by simp [dotProduct, Fin.sum_univ_two]
  aj := by simp [dotProduct, Fin.sum_univ_two]
  bi := by simp [dotProduct, Fin.sum_univ_two]
  bj := by simp [dotProduct, Fin.sum_univ_two]

@[simp] lemma x_std : std.x = ![1,0] := by
  ext k; fin_cases k <;> simp [x]

@[simp] lemma y_std : std.y = ![0,1] := by
  ext k; fin_cases k <;> simp [y]

variable (f : Frame2)

def mat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![f.a, f.b]

def inv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.transpose (Matrix.of ![f.i, f.j])

@[simp] lemma mat_0 : f.mat 0 = f.a := rfl
@[simp] lemma mat_1 : f.mat 1 = f.b := rfl
@[simp] lemma inv_0 (s) : f.inv s 0 = f.i s := rfl
@[simp] lemma inv_1 (s) : f.inv s 1 = f.j s := rfl

lemma mat_inv : f.mat * f.inv = 1 := by
  ext s t
  rw [Matrix.one_apply]
  fin_cases s <;> fin_cases t
  · exact f.ai
  · exact f.aj
  · exact f.bi
  · exact f.bj

lemma inv_mat : f.inv * f.mat = 1 :=
  mul_eq_one_comm.mp f.mat_inv

lemma reconstruct (s t : Fin 2) :
    f.i s * f.a t + f.j s * f.b t = if s = t then 1 else 0 := by
  simpa [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] using
    congrArg (fun M => M s t) f.inv_mat

lemma det_unit :
    f.a 0 * f.b 1 - f.a 1 * f.b 0 = 1 ∨ f.a 0 * f.b 1 - f.a 1 * f.b 0 = -1 := by
  have h : f.mat.det * f.inv.det = 1 := by rw [← Matrix.det_mul, mat_inv, Matrix.det_one]
  simpa [Matrix.det_fin_two] using (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h).imp
    And.left And.left

lemma coprime_a : IsCoprime (f.a 0) (f.a 1) :=
  ⟨f.i 0, f.i 1, by simpa [dotProduct, Fin.sum_univ_two, mul_comm] using f.ai⟩

lemma coprime_b : IsCoprime (f.b 0) (f.b 1) := f.swap.coprime_a

/-- Shear the probing basis by adding a multiple of the second direction
to the first. -/
@[simps]
def shear (n : ℤ) : Frame2 where
  a := f.a
  b := f.b - n • f.a
  i := f.i + n • f.j
  j := f.j
  ai := by rw [dotProduct_add, dotProduct_smul, f.ai, f.aj, smul_zero, add_zero]
  aj := f.aj
  bi := by
    simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct,
      f.ai, f.aj, f.bi, f.bj, smul_zero, sub_zero]
    abel
  bj := by rw [sub_dotProduct, smul_dotProduct, f.bj, f.aj, smul_zero, sub_zero]

@[simp] lemma x_shear (n : ℤ) : (f.shear n).x = f.x + n • f.y := by
  ext; simp [x,y]

@[simp] lemma y_shear (n : ℤ) : (f.shear n).y = f.y := rfl

lemma span_xy (u : Fin 2 → ℝ) :
    ((fun t => (f.a t : ℝ)) ⬝ᵥ u) • f.x + ((fun t => (f.b t : ℝ)) ⬝ᵥ u) • f.y = u := by
  ext s
  have h t : ((f.i s : ℝ) * f.a t + (f.j s : ℝ) * f.b t) = if s = t then (1 : ℝ) else 0 := by
    exact_mod_cast f.reconstruct s t
  calc
    _ = ∑ t, ((f.i s : ℝ) * f.a t + f.j s * f.b t) * u t := by
      simp only [dotProduct, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [h]

lemma exists_of_coprime (u : Fin 2 → ℤ) (h : IsCoprime (u 0) (u 1)) :
    ∃ f : Frame2, f.i = u := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨⟨![p,q], ![-u 1, u 0], u, ![-q,p], ?_, ?_, ?_, ?_⟩, rfl⟩
  · simpa [dotProduct, Fin.sum_univ_two] using h
  · simp [dotProduct, Fin.sum_univ_two, mul_comm]
  · simp [dotProduct, Fin.sum_univ_two, mul_comm]
  · simpa [dotProduct, Fin.sum_univ_two, mul_comm, add_comm] using h

end Frame2

variable {ι : Type*}

lemma alongZI_colZI (a i : Fin 2 → ℤ) (u : ι → ZI) :
    alongZI i (colZI a u) = (a ⬝ᵥ i) • u := by
  ext t : 1
  simp only [alongZI, colZI, smul_smul, Pi.smul_apply, dotProduct, Finset.sum_smul, mul_comm]

lemma Frame2.col_span (f : Frame2) (u : ι × Fin 2 → ZI) :
    colZI f.a (alongZI f.i u) + colZI f.b (alongZI f.j u) = u := by
  funext ⟨t,k⟩
  simp only [colZI, alongZI, Pi.add_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    smul_smul, ← add_smul]
  have h s : f.a k * f.i s + f.b k * f.j s = if s = k then 1 else 0 := by
    simpa only [mul_comm] using f.reconstruct s k
  simp [h, ite_smul]

lemma alongR_coe (i : Fin 2 → ℤ) (u : ι × Fin 2 → ZI) :
    alongR (fun t => (i t : ℝ)) u = (fun t => (alongZI i u t : ℂ)) := by
  funext t
  simp [alongR, alongZI, Complex.real_smul]

lemma Frame2.mixed_pure (f : Frame2) (z : ι → ℍ) (L K : Double ι) :
    Score.mixed z f.x (f.pure L K) = Score.test z L := by
  have e : (Score.mixed z f.x).comp (Double.col f.a) = Score.test z := by
    apply FreeAbelianGroup.lift_ext
    intro u
    rw [AddMonoidHom.comp_apply, Double.col_of, Score.mixed_of, Score.test_of,
      show f.x = fun t => ↑(f.i t) from rfl, alongR_coe, alongZI_colZI, f.ai, one_smul]
  have e' : (Score.mixed z f.x).comp (Double.col f.b) = 0 := by
    apply FreeAbelianGroup.lift_ext
    intro u
    rw [AddMonoidHom.comp_apply, Double.col_of, Score.mixed_of,
      show f.x = fun t => ↑(f.i t) from rfl, alongR_coe, alongZI_colZI, f.bi, zero_smul]
    ext v
    change 2 * v z 0 = 0
    rw [QuadraticMap.map_zero, mul_zero]
  rw [Frame2.pure, map_add, ← AddMonoidHom.comp_apply, e, ← AddMonoidHom.comp_apply, e']
  exact add_zero _

end OAI.NumberTheory.BSD.C11
