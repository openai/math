module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Measure
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Triangle

/-!
# Triangle volume calculation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open MeasureTheory Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bill_pair (i j : ι) (y : ι → ℝ) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : ι → ℝ) k * y k = y i + y j := by
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

lemma mem_pureTest_pair {i j : ι} {t : ℝ} {x} :
    x ∈ pureTest (Pi.single i 1 + Pi.single j 1) t ↔ x.2 i + x.2 j < t := by
  rw [mem_pureTest, bill_pair]

lemma fiber_triangle {a : ι → ℝ} (ha : ∀ i, 0 < a i) {i j : ι} (hne : i ≠ j)
    {h : ℝ} (hh : 0 ≤ h) {d : ℝ} (hd : 0 ≤ d) (hi : d ≤ a i) (hj : d ≤ a j) :
    (fiber h a).real (pureTest (Pi.single i 1 + Pi.single j 1) d) =
      h * d^2 / (2 * a i * a j) := by
  rw [show pureTest (Pi.single i 1 + Pi.single j 1) d = {z | z.2 i + z.2 j < d} by
    ext; exact mem_pureTest_pair, fiber_mass_triangle hh ha hne hd hi hj, mul_div_assoc]

end OAI.NumberTheory.BSD.RADCOM.Jet
