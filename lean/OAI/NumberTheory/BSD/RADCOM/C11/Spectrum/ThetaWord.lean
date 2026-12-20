module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Channel
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Formal theta words

Signed sums of theta letters. In columns y₁,y₂ of the marked point,
a pair of channels a,b gives the letter θ(a·y₁+b·y₂).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev PairChannel (ι : Type*) := Channel ι × Channel ι

abbrev ThetaWord (ι : Type*) := FreeAbelianGroup (PairChannel ι)

variable {ι : Type*}

def zipChannel (z : Fin 2 → ℤ) (c : PairChannel ι) : Channel ι :=
  z 0 • c.1 + z 1 • c.2

def Channel.ofInt (a : ι → ℤ) : Channel ι := fun i => ↑(a i)

@[simp] lemma Channel.ofInt_apply (a : ι → ℤ) (i) : Channel.ofInt a i = a i := rfl

end OAI.NumberTheory.BSD.RADCOM.C11
