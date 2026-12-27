module

public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm

/-!
# Binary recovery for a lattice object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat

variable {P : Probe.{u}} [P.Saturated]

def rationalCut {W : QForm P} (A : Subobject W) : Subobject W.generic :=
  imageSubobject (QForm.genericMap A.arrow)

/-- A binary digit recovery test on a rational-category object with
its discrete lattice of the integral model.

For any list of section values in `D` in that lattice, if their
binary sum lands in `X`, they each land in `Y`. -/
def digitTest (W : QForm P) (D : W.model.src.Part) : Binary W :=
  fun b X Y => ∀ {U : P.C} (x : Fin b → W.model.src U),
    (∀ i, D (x i)) →
    (rationalCut X).part (Frac.ι none W.model.src (∑ i, (2^i.val : ℕ) • x i)) →
    ∀ i, (rationalCut Y).part (Frac.ι none W.model.src (x i))

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
