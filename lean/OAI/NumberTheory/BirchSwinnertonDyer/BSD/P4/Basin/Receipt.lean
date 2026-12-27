module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Inscribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open _root_.CategoryTheory CategoryTheory Shore Rec Filter

/-- Receipt for a Contact: at sufficiently large closing depths,
if it is a matching contact there, then the differential
of the expanded discrepancy comes from compact stages.
-/
lemma receipt (B : Basin) (S : Finset Nat.Primes) {Y : Primary}
    (g : Guarded S) (y : Entry S Y) (m : Marking Y) :
    ∀ᶠ s : Soundings in atTop, ∀ t : B.Touch m, B.Flush s S t →
      ∃ (u : ℝ) (z : B.taper ⟶ (waves (B.lane m.E) u (s.pin S)).term 2),
        z.Potent ∧ z ≫ inc _ u (s.pin S) 2 =
          (B.dab t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti) ≫
            ((banks (B.lane m.E)).sum 1).inr ≫ dB (B.pair m.E).blocks 1 := by
  exact Scribe.exists_receipt (B := B) (m := m) g (m.entry y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
