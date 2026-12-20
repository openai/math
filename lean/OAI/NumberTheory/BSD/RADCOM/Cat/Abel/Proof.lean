module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Task
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Existence
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Charge
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Extend
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.ExtendSym
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.RegPP

/-! # Discharging the abelization task -/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

public theorem theory : AbelTheory where
  abel := abel
  tensor := tensor
  extend := fun j => fun F => fun inj dom => extend_aux j F inj dom (fun H _ _ => ⟨H.regPP⟩)
  extend_sym h := extend_sym h
  extend_iso h := extend_iso h
  trans_ext := fun j => fun h => trans_ext j h
  monoidal := fun j => fun η hu hs => monoidal j η hu hs
  charge := fun j => fun q => charge j q
  length j := length j
  ranked j := ranked j
  complete j := complete j
  product_length j := product_length j

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
