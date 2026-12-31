module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Spin
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Vox estimates

Rectangular Frobenius norms. Rotor projection error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open scoped RealInnerProductSpace

variable {ι m : Type} [Fintype ι] [Fintype m]
  {P d : Matrix ι ι ℂ}

lemma tr_nonneg (h : d.PosSemidef) : 0 ≤ tr d :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

lemma tr_nonneg_gram (h : d.PosSemidef) (A : Matrix ι ι ℂ) :
    0 ≤ tr (Aᴴ * A * d) := by
  rw [mul_assoc,tr_swap]
  exact tr_nonneg (h.mul_mul_conjTranspose_same _)

lemma IsProj.tr_nonneg (p : IsProj P) (h : d.PosSemidef) :
    0 ≤ SW.tr (P * d) := by
  simpa only [p.adj,p.idem] using tr_nonneg_gram h P

lemma pow_gram (A : Matrix ι ι ℂ) (x : Matrix ι m ℂ) :
    ‖A * x‖^2 = ⟪x, (Aᴴ * A) * x⟫ := by
  rw [← tr_left_adj,conjTranspose_mul,← tr_inner]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι] {F : Matrix ι ι ℂ}

lemma gain_sq {e : ℝ} (h : Fᴴ * F = e • 1) (x : Matrix ι m ℂ) :
    ‖F * x‖^2 = e * ‖x‖^2 := by
  rw [pow_gram,h,smul_mul,Matrix.one_mul,real_inner_smul_right,real_inner_self_eq_norm_sq]

lemma Spin.echo (s : Spin F) (x : Matrix ι m ℂ) :
    ‖F * x‖^2 = ‖x‖^2 := by
  rw [pow_gram,s.left,Matrix.one_mul,real_inner_self_eq_norm_sq]

lemma identity_pow : ‖(1 : Matrix ι ι ℂ)‖^2 = Fintype.card ι := by
  rw [← tr_left_adj,conjTranspose_one,mul_one,tr_one]

lemma norm_adj_sq (A : Matrix ι ι ℂ) : ‖Aᴴ‖^2 = ‖A‖^2 := by
  rw [← tr_left_adj,conjTranspose_conjTranspose,tr_right_adj]

lemma Spin.crowd_sq (s : Spin F) :
    ‖crowd F‖^2 ≤ 16 * Fintype.card ι := by
  have h : ‖F‖^2 = ‖(1 : Matrix ι ι ℂ)‖^2 := by simpa using s.echo (1 : Matrix ι ι ℂ)
  have hn : ‖F‖ = ‖(1 : Matrix ι ι ℂ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hadj : ‖Fᴴ‖ = ‖F‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_adj_sq F)
  calc
    _ ≤ (4 * ‖(1 : Matrix ι ι ℂ)‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [s.crowd_eq]
      exact (norm_add_le ..).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
        (by rw [hadj, hn]; linarith))
    _ = _ := by rw [mul_pow,identity_pow]; ring

omit [DecidableEq ι] in
lemma IsProj.contract (p : IsProj P) (x : Matrix ι m ℂ) :
    ‖P * x‖^2 ≤ ‖x‖^2 := by
  have e := pow_gram P x
  rw [p.adj,p.idem] at e
  have u := sq_nonneg ‖x - P * x‖
  rw [norm_sub_sq_real] at u
  linarith

lemma Spin.error {t η} (s : Spin F) (p : TunedTo F P t) (h : 4 - η^2 ≤ t)
    (x : Matrix ι m ℂ) :
    ‖(1+F) * (P*x)‖^2 ≤ η^2 * ‖x‖^2 := by
  have m : crowd F * (P * x) = (4-t) • (P*x) := by
    rw [show crowd F = (4:ℝ) • 1 - detune F by rw [← s.add]; abel,
      Matrix.sub_mul, ← Matrix.mul_assoc (detune F),p.tuned,smul_mul,
      Matrix.one_mul,smul_mul,sub_smul]
  rw [pow_gram, ← crowd,m,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact mul_le_mul (by linarith) (p.proj.contract x) (sq_nonneg _) (sq_nonneg _)

section
variable {E : Type*} [NormedAddCommGroup E]

lemma twice_sq (x y : E) :
    ‖x+y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
    (by linarith [sq_nonneg (‖x‖ - ‖y‖)])

lemma triangle_sq (x y : E) {ε : ℝ} (p : 0 < ε) :
    ‖x+y‖^2 ≤ (1+ε) * ‖x‖^2 + (1+1/ε) * ‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  field_simp
  linarith [sq_nonneg (ε*‖x‖-‖y‖)]

end

end OAI.NumberTheory.Langlands.BlochKato.SW
