module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Rates

/-!
# Phase normalization, global compact exit bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

def root (τ : ℍ) (z : ℂ) : ℂ :=
  (N τ ((ell τ).symm z) : ℂ) * e (((ell τ).symm z) 1 * z / 4)

theorem J_eq (τ z w) :
    J τ z w = root τ z • K τ z w := by
  rw [J,M_eq,root, mul_smul,ContinuousLinearEquiv.apply_symm_apply]

theorem root_norm (τ z) :
    ‖root τ z‖ = (Real.sqrt ‖O τ z‖)⁻¹ := by
  obtain ⟨v,rfl⟩ := (ell τ).surjective z
  let p := e (v 1 * ell τ v / 4)
  have h : e (v 1 * ell τ v / 2) = p^2 := by
    dsimp [p]; rw [sq,←e_add]; congr 1; ring
  have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr (e_ne _)
  rw [root,ContinuousLinearEquiv.symm_apply_apply,norm_mul,N,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),theta,h,norm_mul,norm_pow,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),_root_.mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hp,mul_one]

theorem analyticK (τ z w) : AnalyticAt ℂ (fun ζ => K τ ζ w) z := by
  apply analyticMat
  intro σ j
  simp only [K,of_apply]
  refine AnalyticAt.mul ?_ ?_
  · unfold e; fun_prop
  exact (analyticT τ j _).comp (f := fun ζ => ζ/2 + _)
    (analyticAt_id.div_const.add analyticAt_const)

theorem phase {τ : ℍ} {z} (h : theta τ ((ell τ).symm z) ≠ 0) :
    ∃ α : ℂ → ℂ, (∀ ζ, ‖α ζ‖ = 1) ∧
      ∀ w, AnalyticAt ℂ (fun ζ => α ζ • J τ ζ w) z := by
  rw [theta,ContinuousLinearEquiv.apply_symm_apply,mul_ne_zero_iff] at h
  let c : ℂ := ↑‖O τ z‖ / O τ z
  have hc : ‖c‖ = 1 := by simp [c,h.2]
  let b (ζ : ℂ) := (c * O τ ζ) ^ ((↑(-(1/2) : ℝ)) : ℂ)
  have ba : AnalyticAt ℂ b z := by
    apply AnalyticAt.cpow (analyticAt_const.mul (analyticO τ z)) analyticAt_const
    rw [Pi.mul_apply,div_mul_cancel₀ _ h.2]
    exact Or.inl (by simpa using (norm_pos_iff.mpr h.2))
  have hb (ζ) : ‖b ζ‖ = ‖root τ ζ‖ := by
    rw [root_norm]
    dsimp [b]
    rw [Complex.norm_cpow_real,norm_mul,hc,one_mul,Real.rpow_neg (norm_nonneg _),
      Real.sqrt_eq_rpow]
  classical
  refine ⟨fun ζ => if root τ ζ = 0 then 1 else b ζ / root τ ζ, ?_,fun w => ?_⟩
  · intro ζ
    beta_reduce
    split
    · simp
    · rw [norm_div,hb,div_self]; exact norm_ne_zero_iff.mpr ‹_›
  · apply (ba.smul (analyticK τ z w)).congr
    filter_upwards with ζ
    simp only [J_eq,← mul_smul]
    change b ζ • K τ ζ w = _
    split
    · rename_i h0
      have : b ζ = 0 := norm_eq_zero.mp (by rw [hb,h0,norm_zero])
      rw [h0,this,mul_zero]
    · rw [div_mul_cancel₀ _ ‹_›]

theorem continuousJ {τ : ℍ} {z} (h : theta τ ((ell τ).symm z) ≠ 0) (w) :
    ContinuousAt (fun ζ => J τ ζ w) z := by
  have hr : ContinuousAt (root τ) z := by
    unfold root N
    have hn : Real.sqrt ‖theta τ ((ell τ).symm z)‖ ≠ 0 :=
      (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne'
    fun_prop (disch := assumption)
  simp_rw [J_eq]
  exact hr.smul (analyticK τ z w).continuousAt

structure Frame (τ : ℍ) (C : ℝ) : Prop where
  two : 2 ≤ C
  height : 0.85 ≤ τ.im
  bound : Ell.Bounded τ C
  upper (v) : ‖theta τ v‖ ≤ C
  lower (v) : dlat v ≤ C * ‖theta τ v‖
  m : mass ≤ C

theorem exists_frame {K : Set ℍ} (hK : IsCompact K)
    (hi : ∀ τ ∈ K, 0.85 ≤ τ.im) (hr : ∀ τ ∈ K, |τ.re| ≤ 1) :
    ∃ C₀ ≥ 2, ∀ C ≥ C₀, ∀ τ ∈ K, Frame τ C := by
  obtain ⟨B,-,hb⟩ := exists_bounded hK
  obtain ⟨D,-,hd⟩ := compact_odd hK hi hr
  refine ⟨max 2 (max B (max D mass)),le_max_left .., ?_⟩
  simp only [ge_iff_le,max_le_iff]
  rintro C ⟨h2,hb',hd',hm⟩ τ ht
  exact ⟨h2, hi τ ht, (hb τ ht).mono hb', fun v => (hd τ ht v).1.trans hd',
    fun v => (hd τ ht v).2.trans (by gcongr), hm⟩

theorem sqrt_bound {C x d : ℝ} (hC : 1 ≤ C) (hd : 0 < d) (hd' : d ≤ 1)
    (h : d ≤ C * x) : (Real.sqrt x)⁻¹ ≤ C / d := by
  have hx : 0 < x := pos_of_mul_pos_right (hd.trans_le h) (by linarith)
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hx), div_mul_eq_mul_div,one_le_div hd]
  rcases le_total 1 (Real.sqrt x) with hy|hy
  · exact hd'.trans (one_le_mul_of_one_le_of_one_le hC hy)
  · exact h.trans (mul_le_mul_of_nonneg_left (by
      nlinarith [Real.sq_sqrt hx.le,Real.sqrt_nonneg x]) (by linarith))

theorem d_one (v) : dlat v ≤ 1 := (dlat_le_half _).trans (by norm_num)

namespace Frame

variable {τ : ℍ} {C : ℝ} (h : Frame τ C)
include h

theorem one : 1 ≤ C := h.bound.one_le

theorem pos : 0 < C := h.bound.pos

theorem n_bound {v} (hv : 0 < dlat v) : N τ v ≤ C / dlat v :=
  sqrt_bound h.one hv (d_one _) (h.lower _)

theorem n_inv {v} (hv : 0 < dlat v) : (N τ v)⁻¹ ≤ C / dlat v := by
  rw [N,inv_inv]
  refine le_trans ?_ (le_div_self h.pos.le hv (d_one _))
  rw [Real.sqrt_le_iff]
  exact ⟨h.pos.le,(h.upper _).trans (by nlinarith [h.one])⟩

theorem norm_det {z} (hv : 0 < dlat ((ell τ).symm z)) (w) :
    ‖(J τ z w).det‖ = ‖theta τ ((2:ℝ) • w)‖ := by
  rw [J,det_smul,det_M,norm_mul,norm_neg,norm_mul,norm_pow,Fintype.card_fin,
    Complex.norm_real,N,Real.norm_of_nonneg (by positivity),inv_pow,
    Real.sq_sqrt (norm_nonneg _),←mul_assoc,inv_mul_cancel₀ _,one_mul]
  exact norm_ne_zero_iff.mpr (theta_ne_large h.height hv)

theorem j_bound {z w} (hv : 0 < dlat ((ell τ).symm z)) (hw : 0 < dlat ((2:ℝ) • w)) :
    Both (J τ z w) (C^3 / (dlat ((ell τ).symm z)^2 * dlat ((2:ℝ) • w))) := by
  have hc := h.pos
  have hj : ‖J τ z w‖ ≤ C / dlat ((ell τ).symm z) * C := by
    rw [J,norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ N _ _ from
      inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul (h.n_bound hv) ((M_bound h.height _ _).trans h.m)
      (norm_nonneg _) (by positivity)
  refine (both_div hw ((d_one _).trans h.one) hj ?_).mono ?_
  · rw [h.norm_det hv]
    exact h.lower _
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_div, pow_succ, sq]
    gcongr
    nlinarith [d_one ((ell τ).symm z)]

omit h in
theorem theta_le_O (v) : ‖theta τ v‖ ≤ ‖O τ (ell τ v)‖ := by
  rw [theta,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_e,Real.exp_le_one_iff]
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos])
  simp [ell_im]
  nlinarith [τ.im_pos,sq_nonneg (v 1), mul_nonneg τ.im_pos.le (sq_nonneg (v 1))]

theorem tiny_one {z : ℂ} (hz : ‖z‖ < (C^2)⁻¹) : ‖z‖ < 1 :=
  hz.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ h.one))

theorem lower_z {z : ℂ} (hz : ‖z‖ < (C^2)⁻¹) : ‖z‖ ≤ C^2 * ‖O τ z‖ := by
  have hc := h.pos
  obtain ⟨v,rfl⟩ := (ell τ).surjective z
  have hv : ‖v‖ ≤ 1/2 := calc
    _ ≤ C * ‖ell τ v‖ := h.bound.rev _
    _ ≤ C * (C^2)⁻¹ := by gcongr
    _ = C⁻¹ := by field_simp
    _ ≤ 1/2 := by rw [one_div]; gcongr; exact h.two
  have hn : dlat v = ‖v‖ := by
    have ha i : |v i| ≤ 1/2 := (norm_le_pi_norm v i).trans hv
    rw [dlat_eq,norm_eq,dz_small (ha _),dz_small (ha _)]
  rw [sq,mul_assoc]
  refine (h.bound.bound _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [←hn]
  exact (h.lower _).trans (mul_le_mul_of_nonneg_left (theta_le_O _) hc.le)

theorem root_le {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < (C^2)⁻¹) :
    ‖root τ z‖ ≤ C^2 / ‖z‖ := by
  rw [root_norm]
  exact sqrt_bound (one_le_pow₀ h.one) (norm_pos_iff.mpr hn) (h.tiny_one hz).le
    (h.lower_z hz)

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
