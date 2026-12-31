module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Trial.Baton
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Flash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lift

/-!
# Tariff for the raw imprint
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Scale Filter


namespace Tariff

variable (J : Type) [Fintype J] (k : ℕ)

/-- Lift scale. -/
abbrev lift : HZ := uf.cls (liftD k)

/-- Pivot scale. -/
abbrev inScale : HZ := Flash * lift k

/-- Scale for the final defect: pay also for a trial weight. -/
abbrev outScale : HZ := Trial.baton J * inScale k

/-- Cap in the docket: r times q⁴ times the trial denominator. -/
def cap (n : ℕ) : ℝ :=
  liftD k n * (q n : ℝ)^4 * Trial.count J n

lemma den_lift : Den (lift k) := den_liftD k

lemma den_in : Den (inScale k) := den_flash.mul (den_lift k)

lemma den_out : Den (outScale J k) := (Trial.den_baton J).mul (den_in k)

lemma cls_cap : uf.cls (cap J k) = (outScale J k).intReal := by
  unfold cap outScale inScale Trial.baton Flash lift
  ultra with n
  simp only [Int.cast_pow,Int.cast_mul,Int.cast_natCast,flash,Nat.cast_pow]
  ring

lemma lift_one : ∀ᶠ n in uf.f, (1:ℝ) ≤ liftD k n := by
  have h := (den_lift k).one_le
  unfold lift at h
  ultra at h
  exact h

lemma cap_one : ∀ᶠ n in uf.f, 1 ≤ cap J k n := by
  have h := (den_out J k).one_le
  rw [← cls_cap] at h
  ultra at h
  exact h

lemma qp : QP (uf.cls (cap J k) / (outScale J k).intReal) := by
  rw [cls_cap,div_self (ne_of_gt (zero_lt_one.trans_le (den_out J k).one_le))]
  exact qp_one

end Tariff

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
