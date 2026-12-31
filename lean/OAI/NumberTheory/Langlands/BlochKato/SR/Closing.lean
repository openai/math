module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots
import OAI.NumberTheory.Langlands.BlochKato.SR.Floor
import OAI.NumberTheory.Langlands.BlochKato.SR.Optimize
import OAI.NumberTheory.Langlands.BlochKato.SR.Witness
import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.SkyBeacon
import OAI.NumberTheory.Langlands.BlochKato.SR.Rigidity

/-!
# Closure: upper bound from the Book

Integration file.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]

public theorem pointwise (R : Spectrum ι) (b : ℝ) (h : R.M.AtomLaw R.U b)
    (_hb : 0 ≤ b) : Pointwise R b := by
  obtain ⟨_, beacon⟩ := R.exists_skyBeacon h
  exact beacon.pointwise

public theorem closing : Closing := by
  intro ι _ _ _ R b ρ hb atom A cl book
  exact (book.traced (findsWitness R) cl).claim (pointwise R b atom hb) hb

end OAI.NumberTheory.Langlands.BlochKato.SR
