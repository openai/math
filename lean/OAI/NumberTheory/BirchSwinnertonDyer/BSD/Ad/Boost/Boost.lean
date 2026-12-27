module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.LinearCombination

/-! Hyperbolic field: `SL(2,ℝ)` wire representation. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost

public section
noncomputable section

open Matrix
open scoped UpperHalfPlane ComplexConjugate MatrixGroups

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

@[expose] def m (a b : ℂ) : M := !![a, b; conj b, conj a]

@[simp] theorem m_one : m 1 0 = 1 := by simp [m, one_fin_two]

theorem m_mul (a b c d : ℂ) : m a b * m c d = m (a*c+b*conj d) (a*d+b*conj c) := by
  simp [m, add_comm]

theorem m_det (a b : ℂ) : (m a b).det = (‖a‖:ℂ)^2 - (‖b‖:ℂ)^2 := by
  simp [m, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[expose] def rot (p : ℂ) : M := diagonal ![p, conj p]

theorem rot_eq_m (p : ℂ) : rot p = m p 0 := by
  ext i j : 2; fin_cases i <;> fin_cases j <;> simp [rot,m]

theorem mul_rot (a b p : ℂ) : m a b * rot p = m (a*p) (b*conj p) := by
  simp [rot_eq_m, m_mul]

theorem det_rot {p : ℂ} (hp : ‖p‖=1) : (rot p).det = 1 := by
  simp [rot_eq_m, m_det, hp]

@[expose] def alpha (g : SL(2,ℝ)) : ℂ :=
  ⟨(g 1 1 + g 0 0)/2, (g 0 1 - g 1 0)/2⟩

@[expose] def beta (g : SL(2,ℝ)) : ℂ :=
  ⟨(g 1 1 - g 0 0)/2, (g 0 1 + g 1 0)/2⟩

/-- Wire representation in Cayley frame. -/
@[expose] def rep (g : SL(2,ℝ)) : M := m (alpha g) (beta g)

@[simp] theorem rep_one : rep 1 = 1 := by
  have e : alpha 1 = 1 := by apply Complex.ext <;> norm_num [alpha]
  have b : beta 1 = 0 := by apply Complex.ext <;> simp [beta]
  rw [rep,e,b,m_one]

theorem rep_mul (g h : SL(2,ℝ)) : rep (g*h) = rep g * rep h := by
  unfold rep
  rw [m_mul]
  congr 1 <;> apply Complex.ext <;> simp [alpha,beta,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem norm_alpha_sub_beta (g : SL(2,ℝ)) :
    ‖alpha g‖^2 - ‖beta g‖^2 = 1 := by
  have h := g.property
  rw [det_fin_two] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,alpha,beta]
  linear_combination h

@[simp] theorem det_rep (g : SL(2,ℝ)) : (rep g).det = 1 := by
  rw [rep,m_det]
  exact_mod_cast norm_alpha_sub_beta g

open UpperHalfPlane (I)

@[expose] def cay (z : ℂ) : ℂ := (Complex.I-z)/(Complex.I+z)

@[simp] theorem cay_I : cay Complex.I = 0 := by simp [cay]

theorem norm_cay (z : ℍ) : ‖cay z‖ = Real.tanh (dist z I/2) := by
  rw [UpperHalfPlane.tanh_half_dist,cay,norm_div,dist_eq_norm,dist_eq_norm,
    UpperHalfPlane.coe_I,Complex.conj_I,sub_neg_eq_add,norm_sub_rev,add_comm]

theorem norm_cay_lt_one (z : ℍ) : ‖cay z‖ < 1 := by rw [norm_cay]; exact Real.tanh_lt_one _

private theorem cay_den (z : ℍ) : Complex.I+(z:ℂ) ≠ 0 := by
  intro h; replace h := congrArg Complex.im h
  simp at h
  linarith [z.im_pos]

theorem beta_eq (g : SL(2,ℝ)) : beta g = cay (g • I : ℍ) * conj (alpha g) := by
  have h : (↑(g • I : ℍ) : ℂ) * ((g 1 0:ℂ)*Complex.I + (g 1 1:ℂ)) =
      (g 0 0:ℂ)*Complex.I + (g 0 1:ℂ) := by
    have ne := UpperHalfPlane.denom_ne_zero (g:GL (Fin 2) ℝ) I
    change (g 1 0:ℂ)*Complex.I + (g 1 1:ℂ) ≠ 0 at ne
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simpa using div_mul_cancel₀ ((g 0 0:ℂ)*Complex.I + (g 0 1:ℂ)) ne
  have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
  rw [cay, div_mul_eq_mul_div, eq_div_iff (cay_den _)]
  apply Complex.ext <;> simp [alpha,beta] at hr hi ⊢
  · linear_combination hr
  · linear_combination hi

theorem exists_rot (p : ℂ) (hp : ‖p‖=1) :
    ∃ g : SL(2,ℝ), g • I = I ∧ rep g = rot p := by
  let g : SL(2,ℝ) := ⟨!![p.re,p.im; -p.im,p.re], by
    have h : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
    simpa [Complex.normSq_apply] using h⟩
  have ea : alpha g = p := by
    apply Complex.ext <;> simp [alpha,g]
  have eb : beta g = 0 := by
    apply Complex.ext <;> simp [beta,g]
  refine ⟨g, ?_, by rw [rep, ea, eb, rot_eq_m]⟩
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  rw [beta_eq, ea, cay] at eb
  simp [hn, cay_den, sub_eq_zero] at eb
  exact UpperHalfPlane.ext eb.symm

@[expose] def denom (z : ℂ) : ℝ := (√(1 - ‖cay z‖^2))⁻¹

@[expose] def frame (z : ℂ) : M := m (denom z) (cay z * denom z)

@[simp] theorem frame_I : frame Complex.I = 1 := by simp [frame,denom]

theorem norm_alpha (g : SL(2,ℝ)) : ‖alpha g‖ = denom (g • I : ℍ) := by
  have h := norm_alpha_sub_beta g
  rw [beta_eq, norm_mul, Complex.norm_conj, mul_pow] at h
  have hh : 0 < 1 - ‖cay (g • I : ℍ)‖^2 := by
    have hn := norm_cay_lt_one (g • I)
    nlinarith [norm_nonneg (cay (g • I : ℍ))]
  unfold denom
  rw [← one_div, eq_div_iff (Real.sqrt_pos.mpr hh).ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hh.le]
  linear_combination h

private theorem exists_phase (z : ℂ) : ∃ p : ℂ, ‖p‖=1 ∧ z = (‖z‖:ℂ)*p := by
  by_cases h : z=0
  · exact ⟨1, norm_one, by simp [h]⟩
  refine ⟨z/(‖z‖:ℂ), by simp [h], ?_⟩
  rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]

theorem rep_frame (g : SL(2,ℝ)) :
    ∃ p, ‖p‖=1 ∧ rep g = frame (g • I : ℍ) * rot p := by
  obtain ⟨p,hp,e⟩ := exists_phase (alpha g)
  rw [norm_alpha] at e
  exact ⟨p,hp, by rw [rep,beta_eq,e,map_mul,Complex.conj_ofReal,frame,mul_rot,mul_assoc]⟩

@[simp] theorem det_frame (z : ℍ) : (frame z).det = 1 := by
  obtain ⟨p,hp,e⟩ := rep_frame z.toSL2R
  rw [UpperHalfPlane.toSL2R_smul_I] at e
  have h := congrArg det e
  rwa [det_rep, det_mul, det_rot hp, mul_one, eq_comm] at h

@[expose] def boost (p : ℂ) (t : ℝ) : M := m (Real.cosh t) (Real.sinh t * p)

@[simp] theorem boost_zero (p : ℂ) : boost p 0 = 1 := by simp [boost]

theorem boost_add {p : ℂ} (hp : ‖p‖=1) (s t : ℝ) :
    boost p (s+t) = boost p s * boost p t := by
  have pp : p * conj p = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; simp
  unfold boost
  rw [m_mul, Real.cosh_add, Real.sinh_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  congr 1
  · linear_combination -(Real.sinh s : ℂ)*(Real.sinh t : ℂ)*pp
  · ring

theorem isUnit_boost {p : ℂ} (hp : ‖p‖=1) (t : ℝ) : IsUnit (boost p t) :=
  ⟨⟨boost p t, boost p (-t), by rw [← boost_add hp, add_neg_cancel, boost_zero],
      by rw [← boost_add hp, neg_add_cancel, boost_zero]⟩, rfl⟩

theorem denom_eq (z : ℍ) : denom z = Real.cosh (dist z I/2) := by
  rw [denom, norm_cay, Real.tanh_eq_sinh_div_cosh]
  generalize dist z I/2 = t
  have hp := Real.cosh_pos t
  rw [div_pow, one_sub_div (by positivity), Real.cosh_sq_sub_sinh_sq, one_div, Real.sqrt_inv,
    Real.sqrt_sq hp.le, inv_inv]

theorem frame_boost (z : ℍ) :
    ∃ p, ‖p‖=1 ∧ frame z = boost p (dist z I/2) := by
  obtain ⟨p,hp,e⟩ := exists_phase (cay z)
  refine ⟨p,hp,?_⟩
  rw [norm_cay, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div] at e
  rw [frame,e,denom_eq,boost]
  have hd : (Real.cosh (dist z I/2):ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  congr 1
  field_simp

theorem boost_diagonal {p : ℂ} (hp : ‖p‖=1) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ t, boost p t * U =
      U * diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)] := by
  let a : ℂ := (√2:ℝ)/2
  have ca : conj a = a := by simp [a,map_ofNat]
  have aa : a*a+a*a=1 := by
    have h : ((√2:ℝ):ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    unfold a; linear_combination h/2
  have pp : conj p * p = 1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hp]; simp
  refine ⟨!![p*a,p*a;a,-a], ?_, fun t => ?_⟩
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,ca] <;>
      rw [mul_mul_mul_comm (conj p), pp, one_mul] <;> first | exact aa | exact add_neg_cancel _
  · ext i j : 2
    rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh, Complex.ofReal_add, Complex.ofReal_sub,
      mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [boost,m,Matrix.mul_apply,Fin.sum_univ_two, -Complex.ofReal_sinh, -Complex.ofReal_cosh]
    · ring
    · ring
    · linear_combination (Real.sinh t:ℂ)*a*pp
    · linear_combination (Real.sinh t:ℂ)*a*pp

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost
