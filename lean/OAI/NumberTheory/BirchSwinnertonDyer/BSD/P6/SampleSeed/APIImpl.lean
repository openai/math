module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Sampling

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Entry

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.CategoryTheory CategoryTheory Common P4 Interpolation P5

open Filter
open scoped Topology

lemma interpolation (Y : SampleSeed) (B : Basin) {S : Finset Nat.Primes} (hs : Y.Here S) :
    (∀ (X : Primary), (X.obj ≅ Y.coeff) → Restores B S X Y.euler Y.exponent (Y.pot B S)) ∧
    (∀ (n : ℕ), 0 < n → 0 < ratio (Y.pot B S) Y.euler n) ∧
    Tendsto (ratio (Y.pot B S) Y.euler) atTop (𝓝 1) ∧
    (Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1) →
      ∀ (n : ℕ), 0 < n → ratio (Y.pot B S) Y.euler n = 1) ∧
    (BoundedDenom (ratio (Y.pot B S) Y.euler) →
      Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1)) := by
  have hx : Entry S Y.fundamental :=
    (Y.entry_shift_iff 0 S _ (Iso.refl _)).mpr hs.2
  have r : Restores B S Y.fundamental Y.euler Y.exponent (Y.pot B S) := by
    unfold pot
    rw [dite_eq_left ⟨hs.1,hx⟩]
    exact ⟨Y.exponent_neg,Y.good,Y.real,hs.1,hx,.rfl⟩
  exact ⟨fun _ e => r.iso e.symm, fun _ => r.ratio_pos,
    r.ratio_tendsto, fun h _ => r.ratio_eq_one h, r.realizes⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
