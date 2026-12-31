module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Transverse
public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Incidence

/-!
# Crossing kernel covariance

Descended eigencondition, and simultaneous Heisenberg translation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] {A D : Arm}

omit [PhaseLaws] in
lemma point_move (A : Arm) (x) (w) (t) :
    A.point (t+x 0) (A.move x w).2 = A.point t w.2 + mp A.X *ᵥ x := by
  rw [A.X_mulVec, ← A.point_add]; rfl

namespace Pair

lemma kernel_deck (h : Pair A D) {x} (hp : Periods (mp A.X *ᵥ x)) (w z) :
    h.kernel (A.move x w) z = parity (-A.B) (mp A.X *ᵥ x) * h.kernel w z := by
  obtain ⟨t,s,hc⟩ := h.exists_cross w.2 z.2
  have hc' : Intersects A D (A.move x w).2 z.2 (fun i => t i+x 0) (fun i => s i+0) :=
    hc.translate hp.neg (by intro t s; rw [point_move, add_zero]; abel)
  have hd (p q : Plane) (h : Good A)
      (hq : Periods (q-(p+mp A.X *ᵥ x))) :
      tr A p q = tr A (p+mp A.X *ᵥ x) q * deck A.B 0 (mp A.X *ᵥ x) p := by
    simpa [tr] using (h.tr_comp (x := p) (by simpa using hp) hq).symm
  rw [h.formula _ _ hc', h.formula _ _ hc, Finset.mul_sum, parity_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp' := hc'.period i
  rw [add_zero, point_move] at hp'
  rw [tie, tie, point_move, add_zero, hd _ _ h.left hp', deck, add_zero,
    h.left.move_eval (hp.mulVec _)]
  conv_lhs => rw [← one_mul (_ * _ * _), ← parity_sq A.B (mp A.X *ᵥ x)]
  ring

/-- Deck behavior under unary shift of the transverse variable. -/
lemma kernel_multiplier (h : Pair A D) (f : A.V) (z) :
    HasMultiplier A.e 0 (fun u => h.kernel (f,u) z) := by
  intro u l hl
  let x : Plane := ![0,l]
  have he : mp A.X *ᵥ x = l • vp A.r := by
    rw [A.X_mulVec]
    simp [Arm.point, along, x]
  have hp : Periods (mp A.X *ᵥ x) := by rw [he]; exact (Periods.of_vp _).smul hl
  have := h.kernel_deck hp (f,u) z
  rw [Arm.move, h.kernel_smul, he, parity_smul_vp _ _ hl, deg_neg, ← Arm.e] at this
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, T_zero, phase_neg_right] at this
  dsimp only
  rw [multiplier, add_zero]
  calc
    _ = phase l (A.e*u) * (delta l ^ A.e * h.kernel (f,u) z) := by
      rw [← this, mul_inv_cancel_left₀ (phase_ne _ _)]
    _ = _ := by ring

omit [Division] [TorsionData] [UnaryLaws] in
lemma tr_move (h : Pair A D) {b} (hp : Periods (mp A.B *ᵥ b))
    {p q} (hq : Periods (q-p)) :
    tr A (p+b) (q+b) * pairing b (mp A.B *ᵥ p) * pairing b (mp D.B *ᵥ q) =
      tr A p q := by
  rw [tr_add, h.opp, mp_neg, neg_mulVec, pairing_neg_right, pairing_periods_symm hq hp,
    pairing_mp_mulVec, (mp_symm h.left.sy).eq, mulVec_sub, pairing_sub_right]
  field_simp [pairing_ne]

lemma kernel_move (h : Pair A D) {x y} (he : mp D.X *ᵥ y = mp A.X *ᵥ x)
    (hp : Periods (mp A.B *ᵥ mp A.X *ᵥ x)) (w z) :
    h.kernel (A.move x w) (D.move y z) = h.kernel w z := by
  have hp' : Periods (mp D.B *ᵥ mp D.X *ᵥ y) := by
    rw [he, h.opp, mp_neg, neg_mulVec]
    exact hp.neg
  obtain ⟨t,s,hc⟩ := h.exists_cross w.2 z.2
  have hc' : Intersects A D (A.move x w).2 (D.move y z).2
      (fun i => t i+x 0) (fun i => s i+y 0) :=
    hc.translate Periods.zero (by intro t s; rw [point_move, point_move, he]; abel)
  rw [h.formula _ _ hc', h.formula _ _ hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tie, tie, point_move, point_move, h.left.move_eval hp, h.right.move_eval hp', he,
    ← h.tr_move hp (hc.period i)]
  ring

end Pair
end Corridor
end OAI.NumberTheory.Langlands.ED.Code
