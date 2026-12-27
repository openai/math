module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Voice

/-!
# Reception of columns in the archimedean sheet
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization
open P3 P3.Odd P4 Log SharedCat

variable (R : Realization) [R.World]

/-- An assembled pulse lands in the sheet whenever it lands on the raw wires
in the sense of `RawPulse.Lands`. -/
lemma receives (x : ℝ) (P : Primary) (b : Backdrop) {a s z : ℝ}
    (_ha : 0 < a) (_w : s ≤ b.mass) (_sz : s ≤ z)
    (p : Nat.Primes) (n : ℕ) {t : ℝ}
    (f : Columns.RawPulse P.obj (R.sWire (realAxis x)) s t)
    (h : f.Lands (b.atDepth s) p n)
    (k : R.archL x P.obj.ι s t ⟶ R.archL x P.obj.ι s z)
    (e : ∀ i j, Raw.sumIncl _ i ≫ k ≫ Raw.sumProj _ j = (f.entry j i z).raw) :
    Subobject.push ((R.eye p n).map k) ⊤ ≤ R.sheet x P b a s z p n := by
  exact Seed.receives R x P b a p n f h k e

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
