module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Weil
public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Action

/-!
Kähler identities, algebraic part. No integration required.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  (s : KData X n)
  {e : Patch X n} {z : V n}

def J : Module.End ℂ (Form X) := Ci * s.W
lemma J_apply (a) : s.J a = Ci (s.W a) := rfl

def Ji : Module.End ℂ (Form X) := s.Wi * C
lemma Ji_apply (a) : s.Ji a = s.Wi (C a) := rfl

lemma W_C (a) : s.W (C a) = C (s.W a) :=
  s.ext_normal fun _ _ hz => by rw [s.ev_W hz, ev_C, Blade.W_C, ev_C, s.ev_W hz]

lemma W_Ci (a) : s.W (Ci a) = Ci (s.W a) :=
  s.ext_normal fun _ _ hz => by rw [s.ev_W hz, ev_Ci, Blade.W_Ci, ev_Ci, s.ev_W hz]

lemma Wi_C (a) : s.Wi (C a) = C (s.Wi a) := by
  conv_lhs => rw [← s.W_Wi a, ← W_C, s.Wi_W]

lemma ev_J (hz : Normal s.Ω e z) (a) :
    (s.J a).ev e z = Blade.J (a.ev e z) := by
  rw [J_apply, ← W_Ci, s.ev_W hz, ev_Ci, Blade.J_apply]

lemma J_Ji (a) : s.J (s.Ji a) = a := by
  rw [J_apply, Ji_apply, s.W_Wi, Ci_C]

lemma Ji_J (a) : s.Ji (s.J a) = a := by
  rw [Ji_apply, J_apply, C_Ci, s.Wi_W]

lemma J_J (a) : s.J (s.J a) = (-1 : ℂ)^n • a :=
  s.ext_normal fun _ _ hz => by rw [s.ev_J hz, s.ev_J hz, Blade.J_J, ev_smul]

lemma Ji_eq (a) : s.Ji a = (-1 : ℂ)^n • s.J a := by
  conv_rhs => rw [← s.J_Ji a, J_J, smul_smul, ← mul_pow]
  simp

lemma J_cc (a) : s.J (cc a) = cc (s.J a) :=
  s.ext_normal fun _ _ hz => by rw [s.ev_J hz, ev_cc, ev_cc, s.ev_J hz, Blade.J_cc]

lemma J_paint (f : ℕ → ℕ → ℂ) (a) :
    s.J (paint f a) = paint (fun p q => f (n-q) (n-p)) (s.J a) := by
  apply s.ext_normal
  intro _ _ hz
  rw [s.ev_J hz, ev_paint, ev_paint, s.ev_J hz, Blade.J_apply, Blade.J_apply, Blade.Ci,
    Blade.paint_paint]
  rw [Blade.W_paint (g := fun p q => phase q p * f (n-q) (n-p))]
  · rw [Blade.W_paint (g := fun p q => phase q p) (fun _ _ _ _ h g => phase_turn g h),
      Blade.paint_paint]
    simp [mul_comm]
  · intro p q p' q' h g
    rw [phase_turn g h, show n-q'=p by omega, show n-p'=q by omega]

lemma C_omega : C s.Ω = s.Ω := by
  rw [C, paint_eq_of_mem_band (r := 1) s.K.mixed, one_smul]
  rintro _ _ ⟨rfl,rfl⟩; exact phase_diag _

lemma L_C (a) : s.L (C a) = C (s.L a) := by rw [L_apply, L_apply, C_mul, s.C_omega]

lemma down_C (a) : s.down (C a) = C (s.down a) := by
  rw [down_apply, W_C, L_C, Wi_C, down_apply, map_neg]

lemma down_Ci (a) : s.down (Ci a) = Ci (s.down a) := by
  conv_rhs => rw [← C_Ci a, down_C, Ci_C]

lemma J_down (a) : s.J (s.down a) = -s.L (s.J a) := by
  apply_fun C
  · rw [map_neg, ← L_C, J_apply, J_apply, C_Ci, C_Ci, down_apply, map_neg, W_Wi]
  · exact Function.LeftInverse.injective Ci_C

lemma J_L (a) : s.J (s.L a) = -s.down (s.J a) := by
  have he := s.J_down (s.Ji a)
  rw [J_Ji] at he
  apply_fun s.J at he
  rw [J_J, Ji_eq, map_smul, smul_smul, ← mul_pow, map_neg] at he
  simpa using congrArg Neg.neg he.symm

/-- Codifferential. -/
def sd : Module.End ℂ (Form X) := -(s.Ji * d * s.J)
def sdc : Module.End ℂ (Form X) := C * s.sd * Ci

lemma sd_apply (a) : s.sd a = -s.Ji (d (s.J a)) := rfl
lemma sdc_apply (a) : s.sdc a = C (s.sd (Ci a)) := rfl

lemma sd_apply' (a) : s.sd a = -s.J (d (s.Ji a)) := by
  rw [sd_apply, Ji_eq, Ji_eq, map_smul, map_smul]

lemma sdc_eq (a) : s.sdc a = s.down (d a) - d (s.down a) := by
  rw [sdc_apply, sd_apply', map_neg, J_apply, Ji_apply, C_Ci, C_Ci, turn_d, neg_sub]

lemma sd_eq (a) : s.sd a = dc (s.down a) - s.down (dc a) := by
  have he : s.sd a = Ci (s.sdc (C a)) := by rw [sdc_apply, Ci_C, Ci_C]
  rw [he, sdc_eq, map_sub, ← down_Ci, Ci_d_C, down_C, Ci_d_C, map_neg]
  abel

lemma lap (a) :
    d (s.sd a) + s.sd (d a) = dc (s.sdc a) + s.sdc (dc a) := by
  rw [sd_eq, sd_eq, sdc_eq, sdc_eq, map_sub, map_sub, d_dc, d_dc, map_neg]
  abel

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
