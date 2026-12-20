module

public import OAI.NumberTheory.EllipticRank.ANG.Shade

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind

variable {ι : Type} [Fintype ι]

lemma grazes_slice {k l z : Sector ι} {b : ℝ}
    (h : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ z.cone → (p+q) none = 1 → q none ≤ b) :
    Grazes k l z b := by
  intro p mk q ml mz
  rcases (Sector.nonneg mz).eq_or_lt with e|e
  · rw [←e,mul_zero]
    rw [Pi.add_apply] at e
    linarith only [e,Sector.nonneg mk]
  have r := (inv_pos.mpr e).le
  apply (inv_mul_le_iff₀ e).mp ?_ |>.trans (mul_comm _ b).le
  exact h _ (Sector.smul r mk) _ (Sector.smul r ml) (by rw [←smul_add]; exact Sector.smul r mz)
    (by rw [←smul_add]; exact inv_mul_cancel₀ e.ne')

end OAI.NumberTheory.EllipticRank.ANG
