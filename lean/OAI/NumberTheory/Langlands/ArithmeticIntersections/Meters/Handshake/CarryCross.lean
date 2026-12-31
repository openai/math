module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthBasic

/-!
# Cheap carrier at the middle of a seam
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
variable (c : LocalScene p N) (a : Apt N)

namespace Handshake

open Tensor Real

lemma triangle {H u : ℝ} (h : 0 < H) :
    meanWidth ({⟨u,H/2⟩,0,⟨0,H⟩} : Finset Plane) -
    meanWidth ({0,⟨0,H⟩} : Finset Plane) ≤ u^2 / H := by
  classical
  rw [meanWidth_triple, meanWidth_pair]
  simp only [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, sub_zero, zero_sub, Complex.neg_re, Complex.neg_im, neg_mul_neg,
    zero_mul, zero_add, Real.sqrt_mul_self h.le]
  rw [show u*u+(H-H/2)*(H-H/2) = u*u+(H/2)*(H/2) by ring]
  rw [le_div_iff₀ h]
  nlinarith [Real.sq_sqrt (show 0 ≤ u*u+(H/2)*(H/2) by nlinarith [sq_nonneg u]),
    sq_nonneg (√(u*u+(H/2)*(H/2)) - H/2)]

variable [LocalScene.RecordIncrement] {Z : Type} [Finite Z] [Nonempty Z]

theorem carry (f : X → Z) {H : ℝ} (h : 0 < H) (u : ℝ)
    {s : State c.D.data X}
    (h0 : c.D.record (0,0) id ≤ s) (h1 : c.D.record (0,H) id ≤ s) :
    (s ⊔ c.D.record (a.atTime (H/2) u) f).val ≤
      s.val.shift ((u^2/H * log (Nat.card Z) : ℝ) : EReal) := by
  classical
  have l : 0 ≤ log (Nat.card Z) :=
    log_nonneg (by exact_mod_cast (Nat.card_pos (α := Z)))
  apply (Probe.gap_le_ofReal_iff (by positivity)).mp
  rw [← State.gap, State.gap_sup]
  refine le_trans (State.gap_mono ?_ ?_) ((c.records_gap a
    (s := {0,⟨0,H⟩}) (t := {⟨u,H/2⟩,0,⟨0,H⟩}) (Finset.subset_insert ..)
    ⟨0,by simp,rfl⟩ f).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (triangle h) l)))
  · simp only [Finset.image_insert, Finset.image_singleton,
      Scene.records_insert, Scene.records_singleton]
    simpa [Apt.site] using sup_le ((c.D.record_id _ f).trans h0)
      ((c.D.record_id _ f).trans h1)
  · rw [Finset.image_insert, Scene.records_insert]
    apply le_sup_of_le_left
    simp [Apt.site,Apt.atTime]

end Handshake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
