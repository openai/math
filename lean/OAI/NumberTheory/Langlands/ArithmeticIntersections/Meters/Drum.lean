module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
# Repeating an ordinary label at a target rate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Filter

open scoped Topology

/-- Index n uses belt scalar w and public → proto slot count #I. -/
structure Drum (o : OrdFrame) where
  w : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ w n
  I : ℕ → Type
  [finite : ∀ n, Finite (I n)]
  rate : ℝ
  tends : Tendsto (fun n => w n * Nat.card (I n) * o.R n) o.U.f (𝓝 rate)

attribute [instance] Drum.finite

namespace Drum

open Drawer

variable {o : OrdFrame} (d : Drum o)

def weight (n : ℕ) := d.w n * Nat.card (d.I n)

abbrev ordinary (n : ℕ) := Drawer.ordinary n.factorial (d.w n)
abbrev phys (n : ℕ) := Drawer.phys n.factorial (spool (d.w n))

lemma ordinary_calibrated (n) : Calibrated (d.ordinary n) (d.w n) :=
  calibrated_ord (d.nonneg n) n.factorial_pos
lemma phys_calibrated (n) : Calibrated (d.phys n) (d.w n) :=
  Eq.trans (calibrated_phys _) (spool_rate (d.nonneg n))

lemma rate_nonneg : 0 ≤ d.rate :=
  ge_of_tendsto' d.tends fun n =>
    mul_nonneg (mul_nonneg (d.nonneg n) (Nat.cast_nonneg _)) (o.R_pos n).le

lemma spread {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => x n / o.R n) o.U.f (𝓝 a)) :
    Tendsto (fun n => d.weight n * x n) o.U.f (𝓝 (d.rate * a)) :=
  (d.tends.mul h).congr fun n => by
    rw [mul_assoc _ (o.R n), mul_div_cancel₀ _ (o.R_pos n).ne']; rfl

lemma travel (K : ℕ → Type) [∀ n, Finite (K n)] {a}
    (h : Tendsto (fun n => Nat.card (K n) / o.R n) o.U.f (𝓝 a))
    (t : Travel) (sch) :
    Tendsto (fun n => (t.stamp (d.I n) (K n) n.factorial (spool (d.w n))).story.bill sch)
      o.U.f (𝓝 (d.rate * a * t.h * t.gauge.bill)) :=
  (((d.spread h).mul_const _).mul_const _).congr fun _ => by
    rw [Travel.bill, spool_rate (d.nonneg _)]; rfl

end Drum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
