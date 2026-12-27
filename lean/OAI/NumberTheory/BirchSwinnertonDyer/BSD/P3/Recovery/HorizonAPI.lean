module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Tone
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cabin

/-!
# Horizon existence by spectral annihilation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open NumberField

lemma exists_tone (F : Level) :
    ∃ L > (0:ℝ), ∀ C, Tone C F L := by
  exact (Annihilator.Sweep.broad F).imp fun _ h => ⟨h.1,h.2.tone⟩

lemma tone_three (C : Context) (F : Level)
    (h : F.degree = 2) (hd : |discr F| = 3) : Tone C F (Real.log 3) := by
  exact (Annihilator.Sweep.narrow F h hd).tone C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
