module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Weyl

/-!
Weil phase and star operator.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Complex (I)
open scoped ComplexConjugate

def phase (p q : ℕ) := I^p / I^q

lemma phase_add (p q r s) : phase (p+r) (q+s) = phase p q * phase r s := by
  simp [phase, pow_add, mul_div_mul_comm]

lemma phase_diag (p) : phase p p = 1 := div_self (pow_ne_zero _ Complex.I_ne_zero)

lemma phase_inverse (p q) : phase p q * phase q p = 1 := by
  rw [← phase_add, add_comm, phase_diag]

lemma phase_conj (p q) : conj (phase p q) = phase q p := by
  simp [phase, ← Complex.inv_I, inv_pow]
  rw [div_eq_mul_inv, mul_comm]

lemma phase_sq (p q) : phase p q * phase p q = (-1)^(p+q) := by
  rw [phase, div_mul_div_comm, ← mul_pow, ← mul_pow, Complex.I_mul_I, pow_add,
      div_eq_mul_inv, ← inv_pow]
  simp

lemma phase_turn {n p q p' q'} (hp : p'+q=n) (hq : q'+p=n) :
    phase p q = phase p' q' := by
  rw [phase, phase, div_eq_div_iff (pow_ne_zero _ Complex.I_ne_zero)
    (pow_ne_zero _ Complex.I_ne_zero), ← pow_add, ← pow_add]
  congr 1; omega

namespace Blade
variable {n : ℕ}

def C : Blade n →ₗ[ℂ] Blade n := paint phase
def Ci : Blade n →ₗ[ℂ] Blade n := paint (fun p q => phase q p)
def J : Blade n →ₗ[ℂ] Blade n := W.comp Ci

lemma C_Ci (a : Blade n) : C (Ci a) = a := by
  simp [C, Ci, paint_paint, phase_inverse, paint_const]

lemma Ci_C (a : Blade n) : Ci (C a) = a := by
  simp [C, Ci, paint_paint, phase_inverse, paint_const]

lemma C_C (a : Blade n) : C (C a) = flip a := by
  simp [C, paint_paint, phase_sq, flip_eq]

lemma Ci_Ci (a : Blade n) : Ci (Ci a) = flip a := by
  simp [Ci, paint_paint, phase_sq, flip_eq, add_comm]

lemma C_cc (a : Blade n) : C (cc a) = cc (C a) := by
  simp [C, paint_cc, phase_conj]

lemma Ci_cc (a : Blade n) : Ci (cc a) = cc (Ci a) := by
  simp [Ci, paint_cc, phase_conj]

lemma C_mul (a b : Blade n) : C (a*b) = C a * C b :=
  paint_mul (band_univ a) (band_univ b) (fun _ _ _ _ _ _ => phase_add ..)

lemma Ci_mul (a b : Blade n) : Ci (a*b) = Ci a * Ci b :=
  paint_mul (band_univ a) (band_univ b) (fun _ _ _ _ _ _ => phase_add ..)

lemma W_C (a : Blade n) : W (C a) = C (W a) :=
  W_paint (fun _ _ _ _ => phase_turn) _

lemma W_Ci (a : Blade n) : W (Ci a) = Ci (W a) :=
  W_paint (fun _ _ _ _ h g => phase_turn g h) _

lemma J_apply (a : Blade n) : J a = W (Ci a) := rfl

lemma J_J (a : Blade n) : J (J a) = (-1 : ℂ)^n • a := by
  rw [J_apply, J_apply, ← W_Ci, W_square, Ci_Ci, flip_flip]

lemma J_cc (a : Blade n) : J (cc a) = cc (J a) := by
  rw [J_apply, Ci_cc, W_cc, J_apply]

lemma Ci_put (l : Letter) (a : Blade n) :
    Ci (put l a) = phase l.q l.p • put l (Ci a) := by
  induction a using induction_word with
  | word w =>
    unfold Ci
    rw [put_word, paint_word, q_cons, p_cons, phase_add, paint_word, map_smul,
      smul_smul, put_word]
  | add _ _ h g => rw [map_add, map_add, h, g, map_add, map_add, smul_add]
  | smul _ _ h => rw [map_smul, map_smul, h, map_smul, map_smul, smul_comm]

lemma J_put (l : Letter) (a : Blade n) :
    J (put l a) = (phase l.q l.p * l.sign) • put l.turn (J a) := by
  rw [J_apply, Ci_put, map_smul, W_put, smul_smul, J_apply]

lemma inner_paint (f : ℕ → ℕ → ℂ) (a b : Blade n) :
    inner ℂ (paint f a) b = inner ℂ a (paint (fun p q => conj (f p q)) b) := by
  rw [inner_eq, inner_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_paint, coeff_paint, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  ring

lemma inner_C (a b : Blade n) :
    inner ℂ (C a) b = inner ℂ a (Ci b) := by
  simp [C, Ci, inner_paint, phase_conj]

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
