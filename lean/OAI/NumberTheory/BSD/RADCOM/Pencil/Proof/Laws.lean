module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Represent
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Total
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Cover
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

namespace OAI.NumberTheory.BSD.RADCOM.Pen

public theorem laws [Steps] : Laws where
  toSteps := ‹Steps›
  cover := Proof.cover
  extension hf := by
    obtain ⟨G,hs,hd,e,hg⟩ := Proof.extension_lex hf
    exact ⟨G,hs,hd,e,hg,fun h => Proof.extension_ex h hs hd e hg⟩
  hom := Proof.hom

end OAI.NumberTheory.BSD.RADCOM.Pen
