module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Defs
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Odd theta and two-component theta theta-series identities

Reindex with the classical Jacobi theta of Mathlib, inheriting summability and
analyticity. Establish addition by convolving series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

theorem e_add (z w) : e (z+w) = e z * e w := by simp [e,mul_add,Complex.exp_add]

theorem e_neg (z) : e (-z) = (e z)⁻¹ := by simp [e,Complex.exp_neg]

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_ne (z) : e z ≠ 0 := Complex.exp_ne_zero _

theorem e_int (n : ℤ) : e n = 1 := by
  rw [e, mul_comm _ (n : ℂ)]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem e_eq (z w : ℂ) (n : ℤ) (h : z = w + n) : e z = e w := by rw [h,e_add,e_int,mul_one]

theorem e_half : e (1/2) = -1 := by
  rw [e, ←Complex.exp_pi_mul_I]
  congr 1
  ring

theorem neg_e (z) : -(e z) = e (z+1/2) := by rw [e_add,e_half,mul_neg_one]

theorem ph_e (r : ℝ) : (ph r : ℂ) = e r := ph_val r

theorem norm_e_real (r : ℝ) : ‖e r‖ = 1 := by rw [← ph_e]; simp

theorem norm_e (z) : ‖e z‖ = Real.exp (-2 * π * z.im) := by
  simp [e, Complex.norm_exp]


theorem jac_term (n z τ) :
    jacobiTheta₂_term n z τ = e (n^2 * τ/2 + n*z) := by
  unfold jacobiTheta₂_term e
  congr 1
  ring

theorem otr (τ z n) :
    OT τ z n = e (τ/8 + z/2) * jacobiTheta₂_term n (z + τ/2 + 1/2) τ := by
  rw [OT,jac_term,← e_add]
  congr 1
  ring

theorem ttr (τ z n j) :
    TT τ z (2*n+j) =
      e (j^2 * τ/4 + j*z) * jacobiTheta₂_term n (2*z + j*τ) (2*τ) := by
  rw [TT,jac_term,← e_add]
  congr 1
  push_cast
  ring

theorem O_jac (τ z) : O τ z = e (τ/8 + z/2) * jacobiTheta₂ (z + τ/2 + 1/2) τ := by
  simp_rw [O,otr,tsum_mul_left,jacobiTheta₂]

theorem T_jac (τ z j) : T τ z j =
    e (j.val^2 * τ/4 + j.val*z) * jacobiTheta₂ (2*z+j.val*τ) (2*τ) := by
  simp_rw [T,ttr,tsum_mul_left,jacobiTheta₂]
  push_cast; rfl

theorem hasSumO (τ : ℍ) (z) : HasSum (OT τ z) (O τ z) := by
  rw [O_jac]
  exact ((hasSum_jacobiTheta₂_term _ τ.im_pos).mul_left _).congr_fun (otr _ _)

theorem hasSumT (τ : ℍ) (z) (j : Fin 2) :
    HasSum (fun n => TT τ z (2*n+j.val)) (T τ z j) := by
  simp_rw [T_jac,ttr,Int.cast_natCast]
  exact (hasSum_jacobiTheta₂_term _ (by simp; positivity)).mul_left _

section Regularity

theorem diffO (x : ℂ × ℂ) (h : 0 < x.1.im) :
    DifferentiableAt ℂ (fun p => O p.1 p.2) x := by
  simp_rw [O_jac]
  refine DifferentiableAt.mul ?_ ?_
  · unfold e; fun_prop
  · exact (hasFDerivAt_jacobiTheta₂ _ h).differentiableAt.comp
      (f := fun p => (p.2 + p.1/2 + 1/2,p.1)) x (by fun_prop)

theorem diffT (j) (x : ℂ × ℂ) (h : 0 < x.1.im) :
    DifferentiableAt ℂ (fun p => T p.1 p.2 j) x := by
  simp_rw [T_jac]
  refine DifferentiableAt.mul ?_ ?_
  · unfold e; fun_prop
  · exact (hasFDerivAt_jacobiTheta₂ _ (τ := 2*x.1) (by simpa)).differentiableAt.comp
      (f := fun p => (2*p.2+(j.val:ℂ)*p.1,2*p.1)) x (by fun_prop)

variable {X : Type*} [TopologicalSpace X] {τ : X → ℍ} {z : X → ℂ}

@[fun_prop] theorem continuousO (ht : Continuous τ) (hz : Continuous z) :
    Continuous (fun x => O (τ x) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (diffO _ (τ x).im_pos).continuousAt.comp (f := fun x => ((τ x : ℂ), z x))
    (by fun_prop)

@[fun_prop] theorem continuousT (ht : Continuous τ) (hz : Continuous z) (j) :
    Continuous (fun x => T (τ x) (z x) j) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (diffT _ _ (τ x).im_pos).continuousAt.comp (f := fun x => ((τ x : ℂ), z x))
    (by fun_prop)

@[fun_prop] theorem continuous_e : Continuous e := by unfold e; fun_prop

@[fun_prop] theorem continuous_theta {v : X → V} (ht : Continuous τ) (hv : Continuous v) :
    Continuous (fun x => theta (τ x) (v x)) := by unfold theta; fun_prop

theorem analyticO (t : ℍ) (z) : AnalyticAt ℂ (O t) z := by
  apply Differentiable.analyticAt
  intro x
  exact (diffO _ t.im_pos).comp (f := fun x => ((t : ℂ), x)) x (by fun_prop)

theorem analyticT (t : ℍ) (j z) : AnalyticAt ℂ (fun x => T t x j) z := by
  apply Differentiable.analyticAt
  intro x
  exact (diffT _ _ t.im_pos).comp (f := fun x => ((t : ℂ), x)) x (by fun_prop)

theorem analyticMat {F : ℂ → Mat2} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun x => F x i j) z) : AnalyticAt ℂ F z :=
  AnalyticAt.pi (fun i => AnalyticAt.pi (h i))

theorem analyticR (t : ℍ) (v j) :
    AnalyticAt ℂ (fun x => R (UpperHalfPlane.ofComplex x) v j) (t : ℂ) := by
  let z (x : ℂ) := v 0 + x * v 1
  have h : {x : ℂ | 0 < x.im} ∈ nhds (t : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds t.im_pos
  refine AnalyticAt.congr (f := fun x => e (v 1 * z x) * T x (z x) j)
    (DifferentiableOn.analyticAt ?_ h) ?_
  · intro x hx
    refine DifferentiableAt.differentiableWithinAt (.mul ?_ ?_)
    · unfold e z; fun_prop
    · exact (diffT _ (x,z x) hx).comp (f := fun x => (x,z x)) x (by unfold z; fun_prop)
  · filter_upwards [h] with x hx
    rw [R, ell_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx]

theorem analyticM (t : ℍ) (v w) :
    AnalyticAt ℂ (fun x => M (UpperHalfPlane.ofComplex x) v w) (t : ℂ) :=
  analyticMat (fun _ _ => analyticAt_const.mul (analyticR ..))

end Regularity

section Addition

private theorem times {f g : ℤ → ℂ} {a b} (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun x : ℤ × ℤ => f x.1 * g x.2) (a*b) :=
  h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm

private def changePairs : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := Sum.elim (fun (a,b) => (a+b,a-b-1)) (fun (a,b) => (a+b,a-b))
  invFun := fun (p,q) =>
    if (p+q)%2 = 1 then .inl ((p+q+1)/2,(p-q-1)/2)
    else .inr ((p+q)/2,(p-q)/2)
  left_inv := by
    rintro (⟨a,b⟩ | ⟨a,b⟩) <;> dsimp <;> split <;> simp <;> omega
  right_inv := by
    rintro ⟨p,q⟩
    dsimp
    split <;> simp <;> omega

theorem addition (τ : ℍ) (z u) :
    T τ (z/2+u) 0 * T τ (z/2-u) 1 - T τ (z/2+u) 1 * T τ (z/2-u) 0 =
      -(O τ z * O τ (2*u)) := by
  rw [sub_eq_add_neg]
  refine HasSum.unique ?_ (times (hasSumO τ z) (hasSumO τ (2*u))).neg
  rw [← changePairs.hasSum_iff]
  refine HasSum.sum
    ((times (hasSumT ..) (hasSumT ..)).congr_fun ?_)
    ((times (hasSumT ..) (hasSumT ..)).neg.congr_fun ?_) <;>
    rintro ⟨a,b⟩ <;>
    simp [changePairs, OT, TT, ← e_add]
  · rw [neg_e]; apply e_eq _ _ a; ring
  · apply e_eq _ _ a; ring

end Addition

/-- Holomorphic version of the gate for elliptic exit. -/
def K (τ : ℍ) (z : ℂ) (w : V) : Mat2 :=
  of fun σ j => e (sgn σ * w 1 * z + w 1 * ell τ w) * T τ (z/2 + sgn σ * ell τ w) j

theorem M_eq (τ v w) :
    M τ v w = e (v 1 * ell τ v / 4) • K τ (ell τ v) w := by
  ext σ j
  simp only [M,R,K,Matrix.smul_apply,of_apply,smul_eq_mul,← mul_assoc,← e_add]
  congr 2
  · fin_cases σ <;> simp [br,ell_apply] <;> ring
  · rw [map_add,map_smul,map_smul]
    simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

private theorem minor (p q a b c d : ℂ) :
    p*a*(q*d) - p*b*(q*c) = p*q*(a*d-b*c) := by ring

theorem det_K (τ z w) :
    (K τ z w).det = -(O τ z * theta τ ((2:ℝ) • w)) := by
  simp only [det_fin_two,K,of_apply,minor,sgn_zero,sgn_one,← e_add,Complex.ofReal_one,
    Complex.ofReal_neg,one_mul,neg_one_mul,← sub_eq_add_neg]
  rw [addition,theta,map_smul]
  simp only [Complex.real_smul,Pi.smul_apply, smul_eq_mul]
  push_cast
  ring_nf

theorem det_M (τ v w) :
    (M τ v w).det = -(theta τ v * theta τ ((2:ℝ) • w)) := by
  rw [M_eq, det_smul, det_K, theta, theta, Fintype.card_fin, sq, ← e_add]
  ring_nf

theorem O_neg (τ z) : O τ (-z) = -O τ z := by
  unfold O
  rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun p => ?_
  rw [OT,OT,neg_e,Equiv.subLeft_apply]
  push_cast
  apply e_eq _ _ (-1-p)
  push_cast
  ring

theorem O_zero (τ) : O τ 0 = 0 := by
  have h := O_neg τ 0
  rw [neg_zero] at h
  linear_combination h / 2

theorem theta_neg (τ v) : theta τ (-v) = -(theta τ v) := by
  simp [theta, O_neg]

theorem theta_add (τ v n) :
    theta τ (v + zcast n) =
      (ph ((br (zcast n) v + n 0 * (n 1 : ℝ) + n 0 - n 1) / 2) : ℂ) * theta τ v := by
  rw [theta, theta, O, O]
  conv_rhs => rw [← (Equiv.addRight (n 1)).tsum_eq]
  simp_rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp [ell_apply, OT, br, ph_e, ← e_add]
  apply e_eq _ _ (p * n 0)
  push_cast
  ring

theorem norm_theta_add (τ v n) :
    ‖theta τ (v + zcast n)‖ = ‖theta τ v‖ := by simp [theta_add]

theorem N_add (τ v n) :
    N τ (v + zcast n) = N τ v := by simp [N, norm_theta_add]

theorem T_neg (τ z j) : T τ (-z) j = T τ z j := by
  rw [T,T, ← (Equiv.subLeft (-(j.val : ℤ))).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [TT,TT,Equiv.subLeft_apply]
  congr 1
  push_cast
  ring

private def binary : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun n => 2*n) (fun n => 2*n+1)
  invFun n := if n % 2 = 0 then .inl (n/2) else .inr (n/2)
  left_inv := by
    rintro (n|n) <;> dsimp <;> split <;> simp <;> omega
  right_inv := by
    intro n
    dsimp
    split <;> dsimp <;> omega

theorem T0_jac (τ z) : T τ z 0 = jacobiTheta₂ (2*z) (2*τ) := by simp [T_jac, e_zero]

theorem T_total (τ : ℍ) (z) :
    T τ z 0 + T τ z 1 = jacobiTheta₂ z (τ/2) := by
  refine HasSum.unique ?_ (hasSum_jacobiTheta₂_term z (by simp; positivity))
  rw [← binary.hasSum_iff]
  exact HasSum.sum
    ((hasSumT ..).congr_fun (by intro n; simp [binary, jac_term, TT]; ring_nf))
    ((hasSumT ..).congr_fun (by intro n; simp [binary, jac_term, TT]; ring_nf))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
