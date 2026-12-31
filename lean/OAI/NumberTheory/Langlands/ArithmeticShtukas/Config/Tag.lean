module

public import OAI.NumberTheory.Langlands.Sounds

/-! # Fixed profile at slot shape -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
    (g : Config F) {p : Nat.Primes} (l : g.setup.Scope p)

def postageProfile : Profile g.n g.setup.Emb where
  word := g.d.order.map fun i => (g.d.letter i).toStep g.n
  m := panel.m
  dim := panel.dim

lemma slot_profile (b : Bool) : (g.slot l).profile b = g.postageProfile := by
  refine Profile.ext ?_ rfl (by rfl)
  change List.map (g.slot l).step ((g.slot l).order b) = _
  rw [slot_order,show (g.slot l).step = _ from funext (g.slot_step l)]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
