module

public import OAI.AlgebraicGeometry.Langlands.Betti.Phase

/-!
Weil-twisted exterior derivative.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]
open Complex (I)

def C : Module.End ℂ (Form X) := paint phase
def Ci : Module.End ℂ (Form X) := paint fun p q => phase q p

lemma ev_C (a : Form X) {n} (p : V n → X) (z) :
    (C a).ev p z = Blade.C (a.ev p z) := ev_paint ..
lemma ev_Ci (a : Form X) {n} (p : V n → X) (z) :
    (Ci a).ev p z = Blade.Ci (a.ev p z) := ev_paint ..

lemma C_Ci (a : Form X) : C (Ci a) = a :=
  ext fun _ _ _ _ => by rw [ev_C, ev_Ci, Blade.C_Ci]
lemma Ci_C (a : Form X) : Ci (C a) = a :=
  ext fun _ _ _ _ => by rw [ev_Ci, ev_C, Blade.Ci_C]
lemma C_mul (a b : Form X) : C (a*b) = C a * C b :=
  ext fun _ _ _ _ => by rw [ev_C, ev_mul, Blade.C_mul, ev_mul, ev_C, ev_C]
lemma Ci_mul (a b : Form X) : Ci (a*b) = Ci a * Ci b :=
  ext fun _ _ _ _ => by rw [ev_Ci, ev_mul, Blade.Ci_mul, ev_mul, ev_Ci, ev_Ci]
lemma C_C (a : Form X) : C (C a) = flip a := by
  simp [C, paint_paint, phase_sq, flip]

/-- d twisted by Weil (we fix this sign for dc). -/
def dc : Module.End ℂ (Form X) := C.comp (d.comp Ci)
lemma dc_apply (a : Form X) : dc a = C (d (Ci a)) := rfl

lemma phase_shift₁ (p q) : phase (p+1) q = I * phase p q := by
  rw [phase, phase, pow_succ', mul_div_assoc]

lemma phase_shift₂ (p q) : phase p (q+1) = -I * phase p q := by
  rw [phase, phase, pow_succ, ← div_div, div_eq_mul_inv, Complex.inv_I, mul_comm]

lemma dc_split (a : Form X) :
    dc a = I • dp a + (-I) • dq a := by
  rw [dc_apply, d_split, map_add]
  unfold C Ci
  rw [paint_dp, paint_dq, paint_paint, paint_paint]
  simp_rw [phase_shift₁, phase_shift₂, mul_assoc, phase_inverse, mul_one]
  rw [paint_const, paint_const, map_smul, map_smul]

lemma Ci_d_C (a : Form X) : Ci (d (C a)) = -dc a := by
  rw [dc_split, d_split, map_add]
  unfold C Ci
  rw [paint_dp, paint_dq, paint_paint, paint_paint]
  simp_rw [phase_shift₁, phase_shift₂, mul_assoc, phase_inverse, mul_one]
  rw [paint_const, paint_const, map_smul, map_smul, neg_smul, neg_smul]
  abel

lemma d_dp (a : Form X) : d (dp a) = -dp (d a) := by
  rw [dp_apply, map_sub, d_d, sub_zero, dp_apply, d_d, map_zero]
  abel

lemma d_dq (a : Form X) : d (dq a) = -dq (d a) := by
  rw [dq_apply, map_sub, d_d, d_dp, dq_apply, d_d]
  abel

lemma d_dc (a : Form X) : d (dc a) = -dc (d a) := by
  rw [dc_split, map_add, map_smul, map_smul, d_dp, d_dq, dc_split, smul_neg, smul_neg]
  abel

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
