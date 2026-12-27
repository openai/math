module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Normalization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Shift
import Mathlib.Analysis.Complex.Schwarz

/-!
# Coincident row estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

abbrev X := Fin 2 → ℂ

def ellC (τ : ℍ) (w : X) := w 0 + τ * w 1

def cast (w : V) : X := fun i => w i

def Kext (τ : ℍ) (z : ℂ) (w : X) : Mat2 :=
  of fun σ j => e (sgn σ * w 1 * z + w 1 * ellC τ w) * T τ (z/2 + sgn σ * ellC τ w) j

theorem Kext_cast (τ z w) : Kext τ z (cast w) = K τ z w := by
  ext
  simp [Kext,cast,ellC,K,ell_apply]

theorem norm_cast (w) : ‖cast w‖ = ‖w‖ := by
  refine le_antisymm ?_ ?_ <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr <;> intro i
  · simpa [cast] using norm_le_pi_norm w i
  · simpa [cast] using norm_le_pi_norm (cast w) i

theorem dist_cast (w w') : dist (cast w) (cast w') = ‖w-w'‖ := by
  rw [dist_eq_norm,← norm_cast (w-w')]
  congr 1
  ext i
  simp [cast]

theorem continuousKext : Continuous (fun p : ℍ × ℂ × X => Kext p.1 p.2.1 p.2.2) := by
  apply continuous_matrix
  intro i j
  simp only [Kext,of_apply,ellC]
  fun_prop

theorem diffKext (τ z σ j) : Differentiable ℂ (fun w => Kext τ z w σ j) := by
  simp only [Kext,of_apply,ellC]
  refine Differentiable.mul ?_ ?_
  · unfold e; fun_prop
  · exact Differentiable.comp (g := fun x => T τ x j)
      (fun x => (analyticT ..).differentiableAt) (by fun_prop)

structure Stock (τ : ℍ) (C : ℝ) extends Frame τ C where
  o_bound (z) : ‖z‖ ≤ 1 → ‖O τ z‖ ≤ C
  k_ext (z w) : ‖z‖ ≤ 1 → ‖w‖ ≤ 3 → ‖Kext τ z w‖ ≤ C

theorem stock {S : Set ℍ} (hS : IsCompact S)
    (hi : ∀ τ ∈ S, 0.85 ≤ τ.im) (hr : ∀ τ ∈ S, |τ.re| ≤ 1) :
    ∃ C ≥ 1, ∀ τ ∈ S, Stock τ C := by
  obtain ⟨B,hB,hf⟩ := exists_frame hS hi hr
  have c := isCompact_closedBall (0:ℂ) 1
  obtain ⟨D,hD⟩ := (hS.prod c).exists_bound_of_continuousOn
    (continuousO continuous_fst continuous_snd).continuousOn
  obtain ⟨E,hE⟩ := (hS.prod (c.prod (isCompact_closedBall (0:X) 3))).exists_bound_of_continuousOn
    continuousKext.continuousOn
  refine ⟨max B (max D E), le_max_of_le_left (by linarith), fun τ ht =>
    ⟨hf _ (le_max_left ..) τ ht, ?_, ?_⟩⟩
  · intro z hz
    exact (hD (τ,z) ⟨ht,by simpa⟩).trans (by simp)
  · intro z w hz hw
    exact (hE (τ,z,w) ⟨ht,by simpa,by simpa⟩).trans (by simp)

def diffRow (τ : ℍ) (w : V) (j : Fin 2) (z : ℂ) := K τ z w 1 j - K τ z w 0 j

theorem diffRow_zero (τ w j) : diffRow τ w j 0 = 0 := by rw [diffRow,K_zero,sub_self]

theorem K_entry (τ w σ j z) : AnalyticAt ℂ (fun ζ => K τ ζ w σ j) z := by
  simp only [K,of_apply]
  refine AnalyticAt.mul ?_ ?_
  · unfold e; fun_prop
  exact (analyticT τ j _).comp (f := fun ζ => ζ/2 + _)
    (analyticAt_id.div_const.add analyticAt_const)

theorem diffRow_reg (τ w j) : Differentiable ℂ (diffRow τ w j) :=
  fun _ => (K_entry ..).differentiableAt.sub (K_entry ..).differentiableAt

def D (w : V) := dlat ((2:ℝ) • w)

theorem D_add (w n) : D (w + zcast n) = D w := by
  rw [D,smul_add,show (2:ℝ) • zcast n = zcast (2 • n) by rw [zcast_nsmul,Nat.cast_ofNat],
    dlat_add_zcast,D]

theorem D_le (w) : D w ≤ 1 := d_one _

theorem D_attain (w) : ∃ n, D w = 2 * ‖w - half n‖ := by
  obtain ⟨n,h⟩ := dlat_attain ((2:ℝ) • w)
  refine ⟨n, ?_⟩
  rw [D,h,show (2:ℝ) • w - zcast n = (2:ℝ) • (w-half n) by unfold half; module,norm_smul]
  norm_num

theorem diffRow_add (τ w j z n) :
    ‖diffRow τ (w + zcast n) j z‖ = ‖diffRow τ w j z‖ := by
  simp [diffRow,K_add,←mul_sub]

namespace Stock

variable {τ : ℍ} {C : ℝ} (h : Stock τ C)
include h

theorem k_bound {z} (hz : ‖z‖ ≤ 1) (w) : ‖K τ z w‖ ≤ C := by
  rw [←frac_add_cast w,K_add,norm_smul,ph_norm,one_mul,← Kext_cast]
  apply h.k_ext _ _ hz
  rw [norm_cast]
  exact (norm_frac_le _).trans (by norm_num)

/-- Schwarz in complexified w gives a uniform linear bound on row difference. -/
theorem row_bound {z} (hz : ‖z‖ ≤ 1) (w j) :
    ‖diffRow τ w j z‖ ≤ C * D w := by
  wlog hw : ‖w‖ ≤ 1 generalizing w
  · rw [←frac_add_cast w,diffRow_add,D_add]
    exact this _ (norm_frac_le _)
  obtain ⟨n,hn⟩ := D_attain w
  have hd : ‖w - half n‖ ≤ 1/2 := by linarith [D_le w]
  let c := cast (half n)
  have hc : ‖c‖ ≤ 2 := by
    rw [norm_cast]
    have hx := norm_sub_le w (w-half n)
    rw [sub_sub_cancel] at hx
    linarith
  let f (x : X) := Kext τ z x 1 j - Kext τ z x 0 j
  have hf : Differentiable ℂ f := (diffKext _ _ _ _).sub (diffKext _ _ _ _)
  have h0 : f c = 0 := by dsimp [f,c]; rw [Kext_cast,K_half,sub_self]
  have hm : Set.MapsTo f (Metric.ball c 1) (Metric.closedBall (f c) (C+C)) := by
    intro x hx
    rw [h0,Metric.mem_closedBall,dist_zero_right]
    have hk := h.k_ext z x hz (by
      rw [Metric.mem_ball,dist_eq_norm] at hx
      linarith [norm_sub_norm_le x c])
    exact (norm_sub_le ..).trans (add_le_add
      ((norm_entry_le_entrywise_sup_norm _).trans hk) ((norm_entry_le_entrywise_sup_norm _).trans hk))
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hm
    (z := cast w) (by rw [Metric.mem_ball,dist_cast]; linarith)
  rw [h0,dist_zero_right,div_one,dist_cast] at hs
  simp only [f,Kext_cast] at hs
  rw [hn]
  exact hs.trans_eq (by ring)

/-- Hence also on the analytic slope, by Schwarz in z. -/
theorem slope_bound {z} (hz : ‖z‖ < 1) (w j) :
    ‖dslope (diffRow τ w j) 0 z‖ ≤ C * D w := by
  conv_rhs => rw [← div_one (C * _)]
  refine Complex.norm_dslope_le_div_of_mapsTo_ball
    (diffRow_reg τ w j).differentiableOn ?_ (by simpa)
  intro x hx
  rw [diffRow_zero,Metric.mem_closedBall,dist_zero_right]
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact h.row_bound hx.le _ _

theorem o_linear {z} (hz : ‖z‖ < 1) : ‖O τ z‖ ≤ C * ‖z‖ := by
  have hd : Differentiable ℂ (O τ) := fun _ => (analyticO ..).differentiableAt
  have hm : Set.MapsTo (O τ) (Metric.ball 0 1) (Metric.closedBall (O τ 0) C) := by
    intro x hx
    rw [O_zero,Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact h.o_bound x hx.le
  simpa [O_zero] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm
    (z := z) (by simpa)

end Stock

def tri (z : ℂ) : Mat2 := !![1,0; 1,z]

def left (τ : ℍ) (z : ℂ) := root τ z • tri z

theorem norm_det_left (τ z) :
    ‖(left τ z).det‖ = ‖z‖ / ‖O τ z‖ := by
  rw [left,det_smul,norm_mul,norm_pow,Fintype.card_fin,root_norm,
    inv_pow,Real.sq_sqrt (norm_nonneg _), div_eq_inv_mul]
  simp [tri,det_fin_two]

/-- The left (label-only) factor and inverse bounds. -/
theorem Stock.left_bound {τ : ℍ} {C : ℝ} (h : Stock τ C) {z} (hn : z ≠ 0)
    (hz : ‖z‖ < (C^2)⁻¹) :
    Both (left τ z) (C^3 / ‖z‖) := by
  have h1 := h.toFrame.tiny_one hz
  rw [pow_succ,mul_div_right_comm]
  apply both h.toFrame.one
  · rw [left,norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.toFrame.root_le hn hz)
    refine (norm_le_iff zero_le_one).mpr ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tri,h1.le]
  · have ho : 0 < ‖O τ z‖ :=
      pos_of_mul_pos_right ((norm_pos_iff.mpr hn).trans_le (h.toFrame.lower_z hz)) (sq_nonneg _)
    rw [norm_det_left,←mul_div_assoc,one_le_div ho]
    exact h.o_linear h1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
