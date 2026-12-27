module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Volume


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber

open Lambda Log

variable {R : P2.Realization} [R.World]

/-- Key multiplication for X, with fresh external rank-one factor. -/
def TensorLaw (X : Raw R.A) (s : Set ℝ) : Prop :=
  ∀ {Y Z : Raw R.A}
    {ι κ υ : Type} [Fintype ι] [Fintype κ] [Fintype υ]
    [Unique ι] [Unique κ] [Unique υ]
    {a : Frame X ι} {b : Frame Y κ} {c : Frame Z υ} {e t u},
    Tensor a b c e →
    a.Support t → b.Support u → b.Mild →
    Disjoint t u → Disjoint s u →
    c.key = a.key + b.key

/-- Given an arithmetic cyclic path for X with the compatibility
structure for fresh factors, the tensor law holds off countably many axes. -/
theorem external (X : Raw R.A) (h : Tether R.W R.W (R.W.evalA.obj X)) :
    ∃ s : Set ℝ, s.Countable ∧ TensorLaw X s := by
    obtain ⟨r⟩ := h
    obtain ⟨s, cs, hs⟩ := displacement r
    refine ⟨s, cs, ?_⟩
    intro Y Z ι κ υ _ _ _ _ _ _ a b c e t u tensor ha hb mb dtu dsu
    obtain ⟨r', hr⟩ := hs tensor ha hb mb dtu dsu
    exact key_of_displacement r r' hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber
