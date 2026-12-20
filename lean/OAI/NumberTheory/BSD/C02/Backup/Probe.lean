module

public import OAI.NumberTheory.RankCircuits.Mean
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Linear tests for almost-sure single-edge comparisons

For bounded observables, zero average positive-part violation of the comparison
`f(child) ≤ avg(parent,f) + b` is equivalent to upper bounds on the following
linear functionals. They vanish on constants and have norm ≤2.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Backup

open RankCircuits
open Mean (Bounded)

structure Probe (Ω : Type*) where
  old : Mean Ω
  new : Mean Ω
  readout : Ω → ℝ
  bound i : 0 ≤ readout i ∧ readout i ≤ 1

namespace Probe

variable {Ω : Type*} (P : Probe Ω)

/-- Penalty coefficient. -/
def mass := P.new.avg P.readout

/-- Evaluate the functional. -/
def test (f : Ω → ℝ) : ℝ :=
  P.new.avg (fun i => P.readout i * f i) - P.mass * P.old.avg f

lemma test_const (c : ℝ) : P.test (fun _ => c) = 0 := by
  simp [test, mass]

lemma test_add (f g : Ω → ℝ) :
    P.test (fun i => f i + g i) = P.test f + P.test g := by
  simp [test, mul_add]
  ring

lemma test_sub (f g : Ω → ℝ) :
    P.test (fun i => f i - g i) = P.test f - P.test g := by
  simp [test, mul_sub]
  ring

lemma test_mul (c : ℝ) (f : Ω → ℝ) :
    P.test (fun i => c * f i) = c * P.test f := by
  simp [test, mul_left_comm _ c, mul_sub]

lemma test_eq {f g : Ω → ℝ} (c : ℝ) (h : ∀ i, f i = g i + c) :
    P.test f = P.test g := by
  rw [funext h, test_add, test_const, add_zero]

lemma bounded : Bounded P.readout :=
  ⟨1, fun i => by cash [P.bound i]⟩

lemma mass_bounds : 0 ≤ P.mass ∧ P.mass ≤ 1 :=
  ⟨P.new.ge_const P.bounded (fun i => (P.bound i).1),
    P.new.le_const P.bounded (fun i => (P.bound i).2)⟩

lemma test_le (f : Ω → ℝ) (b : ℝ) (h : ∀ i, |f i| ≤ b) : P.test f ≤ 2 * b := by
  have hf : Bounded f := ⟨_, h⟩
  have l : -b ≤ P.old.avg f := P.old.ge_const hf fun i => (abs_le.mp (h i)).1
  have u : P.new.avg (fun i => P.readout i * f i) ≤ b :=
    P.new.le_const (P.bounded.mul hf) (fun i => by cash [P.bound i, h i])
  obtain ⟨i⟩ := P.old.nonempty
  unfold test
  cash [P.mass_bounds, h i]

lemma test_sub_le (f g : Ω → ℝ) (b : ℝ) (h : ∀ i, |f i - g i| ≤ b) :
    P.test f - P.test g ≤ 2 * b := by
  rw [← test_sub]
  exact P.test_le _ b h

lemma test_split_sub_le (f g k : Ω → ℝ) (p q b c : ℝ)
    (h : ∀ i, |(p * f i + q * g i + c) - k i| ≤ b) :
    p * P.test f + q * P.test g - P.test k ≤ 2 * b := by
  simpa only [test_add, test_mul, test_const, add_zero] using P.test_sub_le _ k b h

lemma charge (f : Ω → ℝ) (b : ℝ) :
    P.test f - P.mass * b =
      P.new.avg (fun i => P.readout i * (f i - (P.old.avg f + b))) := by
  simp only [test, mass, mul_sub, Mean.sub, Mean.mul_const]
  ring

private lemma pospart {f : Ω → ℝ} (hf : Bounded f) : Bounded (fun i => max (f i) 0) := by
  obtain ⟨b, h⟩ := hf
  exact ⟨b, fun i => by cash [h i]⟩

lemma test_le_of_compare {f : Ω → ℝ} (hf : Bounded f) (b : ℝ)
    (h : P.new.avg (fun i => max (f i - (P.old.avg f + b)) 0) = 0) :
    P.test f ≤ P.mass * b := by
  rw [← sub_nonpos, charge, ← h]
  exact P.new.mono (P.bounded.mul (hf.sub (.const _)))
    (pospart (hf.sub (.const _))) (fun i => by cash [P.bound i])

lemma compare_of_test_le (old new : Mean Ω) {f : Ω → ℝ} (hf : Bounded f) (b : ℝ)
    (h : ∀ P : Probe Ω, P.old = old → P.new = new → P.test f ≤ P.mass * b) :
    new.avg (fun i => max (f i - (old.avg f + b)) 0) = 0 := by
  let P : Probe Ω := ⟨old, new, fun i => if old.avg f + b < f i then 1 else 0,
    fun i => by split <;> simp⟩
  have e := sub_nonpos.mpr (h P rfl rfl)
  rw [charge] at e
  refine le_antisymm ?_ (new.ge_const (pospart (hf.sub (.const _))) (fun i => le_max_right ..))
  refine le_of_eq_of_le (congrArg new.avg (funext (fun i => ?_))) e
  simp only [P]
  split <;> cash

end Probe
end OAI.NumberTheory.BSD.C02.Backup
