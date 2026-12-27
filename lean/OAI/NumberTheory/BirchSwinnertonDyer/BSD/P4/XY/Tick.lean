module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane

/-!
# Quantizing the movement

Real elliptic period coordinates of a displacement, quantized on
the dyadic mesh, just rounding in each coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open Y

/-- Integer number of ticks at the mesh scale. -/
def tick (n : ℕ) (v : letter.obj.ι) (z : ℂ) : ℤ :=
  round (mesh n * period.symm z v)

lemma tick_zero (n v) : tick n v 0 = 0 := by
  simp [tick]

lemma tick_error (n v z) : |mesh n * period.symm z v - (tick n v z : ℝ)| ≤ 1 / 2 :=
  abs_sub_round _

open Filter

lemma mesh_rapid (K : ℝ) :
    ∀ᶠ n in atTop, K / mesh n ≤ Real.exp (-((d n : ℝ)^25)) := by
  have hd : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_d
  filter_upwards [((tendsto_pow_atTop (by decide : 25 ≠ 0)).comp hd).eventually
      (eventually_ge_atTop K),
    ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hd).eventually
      (eventually_ge_atTop (2 / Real.log 2))] with n hk h
  change K ≤ (d n : ℝ)^25 at hk
  change 2 / Real.log 2 ≤ (d n : ℝ)^5 at h
  rw [div_le_iff₀ (Real.log_pos (by norm_num))] at h
  have hp : (0 : ℝ) < mesh n := by exact_mod_cast mesh_pos n
  rw [div_le_iff₀ hp, ← Real.exp_log hp, ← Real.exp_add, log_mesh,
    show 30 = 25+5 from rfl, pow_add, mul_assoc]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (d n)) 25)
    (sub_nonneg.mpr h)]

def tickBox (n : ℕ) (z : ℂ) (v : letter.obj.ι) : ℝ :=
  (tick n v z : ℝ) / mesh n

lemma tickBox_precision :
    ∀ᶠ n in atTop, ∀ z : ℂ,
      ‖tickBox n z - period.symm z‖ ≤ Real.exp (-((d n : ℝ)^25)) := by
  filter_upwards [mesh_rapid 1] with n hn z
  refine le_trans ?_ hn
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro v
  have hp : (0 : ℝ) < mesh n := by exact_mod_cast mesh_pos n
  rw [Pi.sub_apply, Real.norm_eq_abs, le_div_iff₀ hp, ← abs_of_nonneg hp.le, ← abs_mul,
    tickBox, sub_mul, div_mul_cancel₀ _ hp.ne', abs_sub_comm, mul_comm]
  exact (tick_error _ _ _).trans (by norm_num)

lemma tickBox_bound : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ ((Hol.D n)^4)⁻¹ →
    ‖tickBox n z‖ < 1 / 2 := by
  let f := period.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : Tendsto (fun n => Real.exp (-((d n : ℝ)^25)) + ‖f‖ * ((Hol.D n)^4)⁻¹)
      atTop (nhds 0) := by
    rw [← add_zero (0:ℝ)]
    apply Tendsto.add
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (by decide)).comp (tendsto_natCast_atTop_atTop.comp tendsto_d))
    rw [← mul_zero ‖f‖]
    exact tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide)).comp Hol.tendsto_D))
  filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    tickBox_precision] with n hn h z hz
  exact (norm_le_norm_sub_add _ (period.symm z)).trans_lt
    ((add_le_add (h z) ((f.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))).trans_lt hn)

lemma tick_bound : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ ((Hol.D n)^4)⁻¹ → ∀ v,
    |(tick n v z : ℝ)| ≤ mesh n := by
  filter_upwards [tickBox_bound] with n h z hz v
  have hv : ‖tickBox n z v‖ ≤ 1 :=
    (norm_le_pi_norm _ _).trans ((h z hz).le.trans (by norm_num))
  have hp : (0 : ℝ) < mesh n := by exact_mod_cast mesh_pos n
  rwa [tickBox, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_one hp] at hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
