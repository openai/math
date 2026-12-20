module

public import OAI.NumberTheory.BSD.C09.Wave.Profile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Profile

open MeasureTheory
variable {G : PhaseGroup} (P Q : Profile G) (z : Z G)

def corr (P Q : Profile G) (z : Z G) : ℝ :=
  ∫ x, x.freq * P x * Q (x*z) ∂κ G

theorem integrable_corr :
    Integrable (fun x => x.freq * P x * Q (x*z)) (κ G) := by
  simpa only [mul_apply, tr_apply, inv_inv, mul_assoc] using (P * Q.tr z⁻¹).integrable_freq

theorem corr_eq_comass : P.corr Q z = (P * Q.tr z⁻¹).comass := by
  simp only [corr, comass, mul_apply, tr_apply, inv_inv, mul_assoc]

theorem freq_mul_corr : z.freq * P.corr Q z = (P.tr z * Q).comass := by
  rw [corr_eq_comass, ← comass_tr, tr_mul, tr_tr, inv_mul_cancel, tr_one]

theorem corr_nonneg : 0 ≤ P.corr Q z := by
  rw [corr_eq_comass]
  exact comass_nonneg _

private theorem contPair (R : Profile G) :
    Continuous (fun S => (R * S).mass) := by
  have hc : Continuous (fun S => R * S) := by
    refine LipschitzWith.continuous (K := ⟨R.height, R.height_nonneg⟩) ?_
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    change dist (R*S) (R*T) ≤ R.height * dist S T
    rw [dist_eq, dist_eq, ← integral_const_mul]
    have hint (X Y : Profile G) : Integrable (fun x => |X x - Y x|) (κ G) :=
      (X.integrable.sub Y.integrable).abs
    refine integral_mono (hint _ _) ((hint S T).const_mul _) fun x => ?_
    rw [mul_apply, mul_apply, ← mul_sub, abs_mul, abs_of_nonneg (R.nonneg x)]
    exact mul_le_mul_of_nonneg_right (R.le_height x) (abs_nonneg _)
  exact continuous_mass.comp hc

theorem continuous_corr : Continuous (P.corr Q) := by
  let R := P.mulCont Z.freq Z.continuous_freq Z.freq_nonneg
  have hc : Continuous (fun z => Q.tr z⁻¹) := continuous_tr continuous_const continuous_inv
  refine ((contPair R).comp hc).congr fun z => ?_
  change (R * Q.tr z⁻¹).mass = P.corr Q z
  simp only [mass, corr, mul_apply, tr_apply, inv_inv]
  rfl

end OAI.NumberTheory.BSD.Profile
