module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Nest
public import OAI.Probability.Langlands.Cov.Shear

/-!
# Covariance ladder for §45

The precision form `|z₀+∑zᵢ|²+exp(-2N)∑|zᵢ|²` uses this fixed
covariance frame. The origin distance estimate via shearing and flats.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Probability.Langlands.Cov

abbrev Rungs (ι : Type) (t : ℕ) := (Σ _ : Fin t, ι)
abbrev Ladder (ι : Type) (t : ℕ) := ι ⊕ Rungs ι t

namespace Ladder

open Probability.Langlands

variable (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ)

def hook : Matrix ι (Rungs ι t) ℂ :=
  Matrix.of fun i j => (1 : Matrix ι ι ℂ) i j.2

def frame (N : ℝ) : Frame (Ladder ι t) :=
  upper (-hook ι t) * Frame.prod 1 (spread N 1)

lemma frame_inv (N) :
    ((frame ι t N)⁻¹ : Frame _).val =
      Matrix.fromBlocks 1 (hook ι t) 0 (Real.exp (-N) • 1) := by
  have e : (spread N (1 : Frame (Rungs ι t)))⁻¹ = spread (-N) 1 := Units.ext rfl
  simp [e,frame, Matrix.fromBlocks_multiply]
  rfl

lemma principal (N r : ℝ) :
    ((scale r (frame ι t N • (1 : Point (Ladder ι t))))⁻¹).sub .inl =
      scale (-r) 1 := by
  rw [Cov.inv_scale,← Cov.scale_sub,Cov.inv_smul_point,Cov.inv_one_point]
  congr 1
  apply Point.ext
  have e : (dual (frame ι t N)).val = _ := congrArg Matrix.conjTranspose (frame_inv ι t N)
  simp [Point.val_sub,Point.val_smul,e,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  rfl

lemma bound (tri : ∀ P Q R : Point (Ladder ι t), dist P R ≤ dist P Q + dist Q R) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n →
      dist 1 (frame ι t (k*n) • (1 : Point (Ladder ι t))) ≤ C*n := by
  let Q := upper (-hook ι t) • (1 : Point (Ladder ι t))
  have dq := Point.dist_nonneg 1 Q
  refine ⟨dist 1 Q + |k| * √(Fintype.card (Rungs ι t)), by positivity, fun n hn => ?_⟩
  rw [add_mul]
  refine (tri _ Q _).trans (add_le_add
    (le_mul_of_one_le_right dq hn) ?_)
  have : 0 ≤ n := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  have e : (1 : Point (Ladder ι t)) = (1 : Point ι).prod 1 :=
    Point.ext Matrix.fromBlocks_one.symm
  rw [frame,mul_smul,Cov.dist_smul,e,Cov.prod_smul_prod,spread_smul,
    one_smul,one_smul,Cov.dist_prod_sq, Cov.dist_scale_sq,mul_pow,mul_pow,mul_pow,sq_abs,
    Real.sq_sqrt (by positivity)]
  simp
  exact le_of_eq (by ring)

variable {t}

/-- Spaced twist exponents `d(j+1)`. -/
def coeff (d ξ : ℝ) (j : Fin t) : ℝ :=
  (-1 : ℝ) ^ j.val * t.choose (j.val+1) * Real.exp (-(d*(j.val+1:ℝ))*ξ)

lemma coeff_glow (d ξ x : ℝ) (j : Fin t) :
    coeff d ξ j * Real.exp (-(d*(j.val+1:ℝ))*x) = coeff d (x+ξ) j := by
  rw [coeff,coeff,mul_assoc, ←Real.exp_add,← mul_add, add_comm ξ]

lemma coeff_sum (d x : ℝ) (t : ℕ) :
    -1 + ∑ j : Fin t, coeff d x j = -(1-Real.exp (-d*x))^t := by
  rw [show 1-Real.exp (-d*x) = -Real.exp (-d*x) + 1 by ring, add_pow,
      Finset.sum_range_succ', ←Fin.sum_univ_eq_sum_range]
  simp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff,show -(d*(j.val+1:ℝ))*x = (↑(j.val+1):ℝ) * -(d*x) by push_cast; ring,
      Real.exp_nat_mul, neg_pow (Real.exp _), pow_succ (-1:ℝ)]
  ring

variable {ι}

def coils {R : Type} [Ring R] (c : Fin t → R) : Matrix (Rungs ι t) ι R :=
  Matrix.of fun i j => if i.2 = j then c i.1 else 0

def mainA {R : Type} [Ring R] (c : Fin t → R) : Matrix (Ladder ι t) ι R :=
  Matrix.fromRows (-1) (coils c)

def mainB {R : Type} [Ring R] (c : Fin t → R) (V : Matrix ι ι R) :
    Matrix (Ladder ι t) ι R :=
  Matrix.fromRows 0 (coils c * V)

def coilsAt (t : ℕ) (d x : ℝ) : Fin t → ℂ := fun j => coeff d x j

lemma hook_coils (c : Fin t → ℝ) :
    hook ι t * coils (fun j => (c j : ℂ)) = (∑ j, c j) • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sigma,hook,coils,Matrix.one_apply]

def shape (ι : Type) [DecidableEq ι] (t : ℕ) (d : ℝ)
    (p : ℝ × ℝ × ℝ) : Matrix (Ladder ι t) ι ℂ :=
  Matrix.fromRows (p.1 • 1) (p.2.1 • coils (coilsAt t d p.2.2))

lemma whiskA (N ξ d x : ℝ) :
    whisk (frame ι t N) (ξ/2) (mainA (coilsAt t d x)) =
    shape ι t d (Real.exp (ξ/2) * -(1-Real.exp (-d*x))^t,
      Real.exp (ξ/2-N), x) := by
  unfold coilsAt
  rw [whisk,frame_inv,mainA,Matrix.fromBlocks_mul_fromRows,hook_coils,
    Matrix.one_mul,Matrix.zero_mul,zero_add,
    Matrix.smul_mul,Matrix.one_mul, shape,←coeff_sum d x t]
  simp only [mul_smul,add_smul,neg_one_smul, sub_eq_add_neg, Real.exp_add]
  ext (i|i) j <;> rfl

def top (ι : Type) [DecidableEq ι] (t : ℕ) : Matrix (Ladder ι t) ι ℂ := Matrix.fromRows 1 0

lemma whiskB (N ξ : ℝ) (c : Fin t → ℂ) (V : Matrix ι ι ℂ) :
    whisk (frame ι t N) (ξ/2) (mainB c V) =
      whisk (frame ι t N) (ξ/2) (mainA c) * V +
      top ι t * (Real.exp (ξ/2) • V) := by
  have h : mainB c V = ((mainA c : Matrix (Ladder ι t) ι ℂ) + top ι t) * V := by
    simp only [Matrix.add_mul, mainA,top,Matrix.fromRows_mul,mainB]
    ext (i|i) j <;> simp
  rw [h,whisk,whisk,frame_inv, ←Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,smul_add]
  simp [top,Matrix.fromBlocks_mul_fromRows]

variable (ι t)

lemma compact (d B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q r, |p| ≤ B → |q| ≤ 1 → |r| ≤ 1 → ‖shape ι t d (p,q,r)‖ ≤ C := by
  have h : Continuous (shape ι t d) := by
    refine continuous_matrix fun i j => ?_
    rcases i with i | i
    · simp [shape]
      fun_prop
    · by_cases e : i.2 = j
      · simp [shape,coils,e,coilsAt,coeff]
        fun_prop
      · simp [shape,coils,e]; fun_prop
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_Icc (a := -B) (b := B)).prod
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))))
    h.continuousOn
  exact ⟨max C 0,le_max_right ..,fun _ _ _ a b c =>
    (hC _ ⟨abs_le.mp a,abs_le.mp b,abs_le.mp c⟩).trans (le_max_left ..)⟩

lemma whisk_bound {d δ k K : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : k/2 ≤ δ*t) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {ξ x : ℝ},
      n ≤ ξ → ξ ≤ k*n → |x + ξ| ≤ Real.exp (-δ*n) →
      ∀ {V : Matrix ι ι ℂ}, ‖V‖ ≤ Real.exp (x/2) * K →
      let c := coilsAt t d (x+ξ)
      let F := frame ι t (k*n)
      ‖whisk F (ξ/2) (mainA c)‖ ≤ C ∧ ‖whisk F (ξ/2) (mainB c V)‖ ≤ C := by
  obtain ⟨B,b,h⟩ := compact ι t d ((2*d)^t)
  refine ⟨max B (B*K+‖top ι t‖*(Real.exp 1*K)),b.trans (le_max_left ..),?_⟩
  have l : Tendsto (fun n => d * Real.exp (-δ*n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))).const_mul d
  filter_upwards [eventually_ge_atTop 1, l.eventually_le_const zero_lt_one] with n hn hn'
  intro ξ x lo hi band V v
  have bx : |x+ξ| ≤ 1 := band.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have up := (le_abs_self _).trans bx
  have w : ‖whisk (frame ι t (k*n)) (ξ/2) (mainA (coilsAt t d (x+ξ)))‖ ≤ B := by
    rw [whiskA]
    apply h _ _ _ _ (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)) bx
    have s : |-d*(x+ξ)| ≤ d*Real.exp (-δ*n) := by
      simpa [abs_mul,abs_of_nonneg hd] using mul_le_mul_of_nonneg_left band hd
    rw [abs_mul,abs_neg,abs_pow,abs_sub_comm,abs_of_pos (Real.exp_pos _)]
    have e := (Real.abs_exp_sub_one_le (s.trans hn')).trans
      (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e t)
      (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc 2, mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ n by linarith)]))
  refine ⟨w.trans (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
  rw [whiskB]
  refine (norm_add_le ..).trans (add_le_add
    ((Matrix.frobenius_norm_mul ..).trans (mul_le_mul w (v.trans
      (mul_le_of_le_one_left hK (Real.exp_le_one_iff.mpr (by linarith)))) (norm_nonneg _) b))
    ((Matrix.frobenius_norm_mul ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans ?_
  rw [←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hK

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.SR
