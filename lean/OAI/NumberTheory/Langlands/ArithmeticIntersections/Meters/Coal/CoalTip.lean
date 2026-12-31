module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire

/-!
# Carry at bottom endpoint
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Tensor Real
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N : Type}
variable (c : LocalScene p N) (a : Apt N) {H x : ℝ}

def tip (H x : ℝ) := x/2 + x^2 / H

lemma tip_nonneg (h : 0 < H) (hx : 0 ≤ x) : 0 ≤ tip H x := by unfold tip; positivity

lemma triangle (h : 0 < H) (hx : 0 ≤ x) :
    meanWidth ({(x : Plane),0,⟨0,H⟩} : Finset Plane) -
    meanWidth ({0,⟨0,H⟩} : Finset Plane) ≤ tip H x := by
  classical
  rw [meanWidth_triple, meanWidth_pair]
  simp only [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re,Complex.ofReal_im,sub_zero, zero_sub, Complex.neg_re,
    Complex.neg_im, neg_mul_neg,zero_mul, zero_add, add_zero,
    Real.sqrt_mul_self h.le,Real.sqrt_mul_self hx]
  have hh : √(x*x+H*H) - H ≤ x^2 / H := by
    rw [le_div_iff₀ h]
    nlinarith [Real.sq_sqrt (show 0 ≤ x*x+H*H by positivity),
      sq_nonneg (√(x*x+H*H) - H)]
  unfold tip
  linarith [show 0 ≤ x^2/H by positivity]

variable {B Z : Type} [Finite B] [Finite Z] [Nonempty Z]
variable [LocalScene.RecordIncrement] [Nontrivial N]

lemma tip_record (f : B → Z) (h : 0 < H) (hx : 0 ≤ x)
    {s : State c.D.data B}
    (h0 : c.D.record (0,0) id ≤ s) (h1 : c.D.record (0,H) id ≤ s) :
    (s ⊔ c.D.record (a.atTime 0 x) f).val ≤
      s.val.shift ((tip H x * log (Nat.card Z) : ℝ) : EReal) := by
  classical
  have l : 0 ≤ log (Nat.card Z) :=
    log_nonneg (by exact_mod_cast (Nat.card_pos (α := Z)))
  apply (Probe.gap_le_ofReal_iff (mul_nonneg (tip_nonneg h hx) l)).mp
  rw [← State.gap, State.gap_sup]
  refine le_trans (State.gap_mono ?_ ?_) ((c.records_gap a
    (s := {0,⟨0,H⟩}) (t := {(x : Plane),0,⟨0,H⟩}) (Finset.subset_insert ..)
    ⟨0,by simp,rfl⟩ f).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (triangle h hx) l)))
  · simp only [Finset.image_insert, Finset.image_singleton,
      Scene.records_insert, Scene.records_singleton]
    simpa [Apt.site] using sup_le ((c.D.record_id _ f).trans h0)
      ((c.D.record_id _ f).trans h1)
  · simp [Apt.site,Apt.atTime]
end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
