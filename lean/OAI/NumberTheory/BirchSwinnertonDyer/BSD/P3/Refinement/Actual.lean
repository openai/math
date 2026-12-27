module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SoundPlus

/-! # The canonical layer on two axes of a refinement -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Current
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable (B : AxBlock (Axis z) I)

def pairLayer (ne : x ≠ y) :
    Layer n (R.apply _ (M.palettePlus n B.s))
      (Real.log (p.val ^ n : ℕ) / R.b ^ Nat.card I) ((M.fplus n).mat B) x y where
  S := M.sounder n B
  A := M.phaseActions n B
  ne := ne
  measured := M.phase_measured n B
  matchW a := by
    rw [M.phase_wk0,M.phase_wk0]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
