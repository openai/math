module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor

/-!
# Heisenberg calculation in an indefinite frame

We use a Hom space between positive unary codes. It has an action
of the negative width after pullback. Equivalently for calculations
on the crossed pairing, this corresponds to translating the samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

open Module

variable {A : Arm} {d : ℤ}

section
variable [Phases] [PhaseLaws]

lemma phase_int (d : ℤ) (s t : P) :
    phase (d*s) t = phase s (d*t) := by
  rw [phase_balanced, star_intCast]

lemma phase_int_self (d : ℤ) (s : P) : phase s (d*s) = 1 := by
  rw [← zsmul_eq_mul, phase_zsmul_right, phase_self, _root_.one_zpow]

lemma parity_neg (B : Mat) (x : Plane) : parity (-B) x = parity B x := by
  apply mul_right_cancel₀ (parity_ne B x)
  rw [← parity_mul, neg_add_cancel, ← sq, parity_sq]
  simp [parity, deg]

lemma parity_diagonal (d e : ℤ) {x} (hx : Periods x) :
    parity (diagonal₂ (-d) e) x = delta (x 0) ^ d * delta (x 1) ^ e := by
  let p : Dir := ![1,0]
  let q : Dir := ![0,1]
  have h : x 0 • vp p + x 1 • vp q = x := by
    funext i; fin_cases i <;> simp [p,q]
  have sy : (diagonal₂ (-d) e).IsSymm := by
    unfold Matrix.IsSymm; ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  nth_rw 1 [← h]
  rw [parity_add sy ((Periods.of_vp p).smul (hx _)) ((Periods.of_vp q).smul (hx _)),
    parity_smul_vp _ _ (hx _), parity_smul_vp _ _ (hx _), mulVec_smul, ← vp_mulVec,
    pairing_smul_vp]
  simp [deg, p, q, diagonal₂, mulVec, dotProduct, Fin.sum_univ_two]
  left; rw [← _root_.inv_zpow, delta_inv]

end

lemma mp_diag_zero (d e : ℤ) (x : Plane) :
    (mp (diagonal₂ (-d) e) *ᵥ x) 0 = -(d * x 0) := by
  simp [diagonal₂, mulVec, dotProduct, Fin.sum_univ_two]

lemma mp_diag_one (d e : ℤ) (x : Plane) :
    (mp (diagonal₂ (-d) e) *ᵥ x) 1 = e * x 1 := by
  simp [diagonal₂, mulVec, dotProduct, Fin.sum_univ_two]

variable [Phases] [Division] [TorsionData] [UnaryLaws]

open scoped Classical in
def T (d : ℤ) (s : P) : End K0 (code d 0) :=
  if hs : Period (d*s) then
    { toFun f := ⟨(fun t => f.val (t + -s)) * phase (d*s),
        by simpa using code_phase (code_shift f.property (-s)) hs⟩
      map_add' _ _ := Subtype.ext (funext fun _ => add_mul ..)
      map_smul' _ _ := Subtype.ext (funext fun _ => mul_assoc ..) }
  else 0

variable [PhaseLaws]

lemma T_spec {s} (hs : Period (d*s)) (f : code d 0) (t) :
    (T d s f).val (t+s) = phase s (d*t) * f.val t := by
  classical
  rw [T, dite_eq_left hs]
  change f.val _ * phase (d*s) (t+s) = _
  rw [phase_add_right, phase_int, phase_int, phase_int_self, mul_one, add_neg_cancel_right, mul_comm]

lemma T_mul {s t} (hs : Period (d*s)) (ht : Period (d*t)) (f : code d 0) :
    T d s (T d t f) = phase s (d*t) • T d (s+t) f := by
  have ha : Period (d*(s+t)) := by rw [mul_add]; exact hs.add ht
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨x,rfl⟩ : ∃ z, x = z+(s+t) := ⟨_, (sub_add_cancel ..).symm⟩
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, T_spec ha, smul_eq_mul]
  rw [← add_assoc, add_right_comm, T_spec hs, T_spec ht, mul_add,
    phase_add_right, phase_add_left]
  ring

lemma T_period {s} (hs : Period s) (f : code d 0) :
    T d s f = delta s ^ d • f := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨x,rfl⟩ : ∃ z, x = z+s := ⟨_, (sub_add_cancel ..).symm⟩
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, T_spec ((period_intCast _).mul hs),
    f.property.1 _ _ hs, multiplier, add_zero, mul_assoc, ← mul_assoc, ← mul_zpow,
    ← sq, delta_sq, _root_.one_zpow, one_mul]

lemma T_zero (f : code d 0) : T d 0 f = f := by
  simp [T_period period_zero]

lemma T_surjective {s} (hs : Period (d*s)) : Function.Surjective (T d s) := by
  intro f
  refine ⟨T d (-s) f, ?_⟩
  rw [T_mul hs (by rw [mul_neg]; exact hs.neg)]
  simp [phase_int_self, T_zero]

def Arm.move (A : Arm) (x : Plane) (w : A.Sample) : A.Sample :=
  (phase (x 1) (-(A.e*w.2)) • T A.d (x 0) w.1, w.2 + x 1)

def Arm.action (A : Arm) (x : Plane) : End K0 A.Hom where
  toFun L := T A.e (-x 1) ∘ₗ L ∘ₗ T A.d (x 0)
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

omit [PhaseLaws] in
lemma Arm.action_apply (A : Arm) (x : Plane) (L : A.Hom) (f) :
    A.action x L f = T A.e (-x 1) (L (T A.d (x 0) f)) := rfl

lemma Arm.heis (A : Arm) : Heis (V := A.Hom) (diagonal₂ (-A.d) A.e) A.action where
  zero := by
    ext L f : 2
    simp [Arm.action_apply, T_zero]
  mul {x y} hx hy := by
    have hd z (hz : Periods (mp (diagonal₂ (-A.d) A.e) *ᵥ z)) :
        Period (A.d * z 0) := by simpa [mp_diag_zero] using (hz 0).neg
    have he z (hz : Periods (mp (diagonal₂ (-A.d) A.e) *ᵥ z)) :
        Period (A.e * -z 1) := by simpa [mp_diag_one] using (hz 1).neg
    ext L f : 2
    rw [End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Arm.action_apply,
      Arm.action_apply, Arm.action_apply, T_mul (he _ hx) (he _ hy), T_mul (hd _ hy) (hd _ hx),
      map_smul, map_smul, smul_smul, pairing, Fin.prod_univ_two, mp_diag_zero, mp_diag_one,
      mul_neg, phase_neg_left, phase_neg_right, inv_inv, phase_swap (y 0), phase_int,
      phase_neg_right, add_comm (y 0), ← neg_add, mul_comm]
    rfl
  period {x} hx := by
    ext L f : 2
    rw [Arm.action_apply, T_period (hx 1).neg, T_period (hx 0), map_smul, smul_smul,
      parity_diagonal _ _ hx, delta_neg (hx 1), mul_comm]
    rfl

lemma Good.heis (h : Good A) : Heis (V := A.Hom) (A.Xᵀ * -A.B * A.X) A.action :=
  h.diagonal.symm ▸ A.heis

def Arm.center (A : Arm) := descended (V := A.Hom) (-A.B) A.X A.action

lemma Good.center_dim (h : Good A) : finrank K0 A.center = (-A.B.det).toNat := by
  have ht := h.heis.finrank_mul h.sy.neg (by rw [det_neg_mat]; exact h.neg.ne) h.X_det_ne
  rw [finrank_linearMap, UnaryLaws.finrank h.pos, UnaryLaws.finrank h.e_pos,
    Int.natCast_mul, Int.toNat_of_nonneg h.pos.le, Int.toNat_of_nonneg h.e_pos.le,
    h.e_val, mul_comm (-_), ← mul_assoc, ← sq, A.X_det, ← Arm.center] at ht
  have := mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne') ht
  omega

/-- Test a Hom against a sample. -/
def read (w : A.Sample) : Dual K0 A.Hom where
  toFun L := (L w.1).val w.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [UnaryLaws] [PhaseLaws] in
lemma read_apply (w : A.Sample) (L) : read w L = (L w.1).val w.2 := rfl

omit [UnaryLaws] [PhaseLaws] in
lemma read_ext {L L' : A.Hom} (h : ∀ w, read w L = read w L') : L = L' :=
  LinearMap.ext fun f => Subtype.ext (funext fun u => h (f,u))

namespace Good

omit [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] in
lemma move_d (h : Good A) {x} (hx : Periods (mp A.B *ᵥ mp A.X *ᵥ x)) :
    Period (A.d * x 0) := by
  rw [← h.point_p (x 0) (x 1), ← A.X_mulVec]
  exact (Periods.of_vp _).dot hx

lemma move_surjective (h : Good A) {x} (hx : Periods (mp A.B *ᵥ mp A.X *ᵥ x)) :
    Function.Surjective (A.move x) := by
  rintro ⟨g,v⟩
  obtain ⟨u,rfl⟩ : ∃ u, v = u+x 1 := ⟨_, (sub_add_cancel ..).symm⟩
  obtain ⟨f,hf⟩ := T_surjective (h.move_d hx) ((phase (x 1) (-(A.e*u)))⁻¹ • g)
  exact ⟨(f,u), Prod.ext (by simp only [Arm.move, hf, smul_inv_smul₀ (phase_ne _ _)]) rfl⟩

lemma move_eval (h : Good A) {x} (hx : Periods (mp A.B *ᵥ mp A.X *ᵥ x))
    (w : A.Sample) (t) :
    (A.move x w).1.val (t+x 0) =
      pairing (mp A.X *ᵥ x) (mp A.B *ᵥ A.point t w.2) * w.1.val t := by
  simp only [Arm.move, Submodule.coe_smul_of_tower, Pi.smul_apply]
  rw [T_spec (h.move_d hx), A.X_mulVec, Arm.point, along, pairing_add_left,
    pairing_smul_vp_left, pairing_smul_vp_left, h.point_p, h.point_r, mul_assoc, smul_eq_mul]

lemma read_action (h : Good A) {x} (hx : Periods (mp A.B *ᵥ mp A.X *ᵥ x)) (w L) :
    read w (A.action x L) = read (A.move x w) L := by
  have he : Period (A.e * -x 1) := by
    rw [mul_neg, ← h.point_r (x 0) (x 1), ← A.X_mulVec]
    exact (Periods.of_vp _).dot hx
  simp only [read_apply, Arm.action_apply, Arm.move, map_smul, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← add_neg_cancel_right w.2 (x 1), T_spec he]
  rw [mul_add, phase_neg_left, phase_add_right, phase_int_self, phase_neg_right, mul_one]

end Good

end Corridor
end OAI.NumberTheory.Langlands.ED.Code
