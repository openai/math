module
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.RankCircuits.Spectrum.Action

/-! # Spectral frame of a Deck (Fan Base) -/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM

abbrev Deck.frm (D : Deck Fan.E) : Spectrum.Frame D.S where
  E := Fan.E
  apt := D.a

end OAI.NumberTheory.BSD.RADCOM.TPM
