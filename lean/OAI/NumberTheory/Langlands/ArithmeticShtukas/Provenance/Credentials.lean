module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Orders
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Retake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Dedication
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Recognized.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Delivery

/-! Credentials to check on a date. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications
open scoped AG.Concrete Concrete

structure Credentials [Zenith] (t : HalfDay) : Prop where
  orders : Orders t
  retakes (o : Offering t) (b : Program o.r (estate o)) : Retakes b
  recognized : OTrial.Recognized t.W.toPallas
  shakes : ∀ d hd, (t.W.o d hd).Shakes (t.W.scope d hd)
  cap_date : CapDate t
  ecology : t.day.W.Ecology t.c
  dining : CloudKitchen.Dining t.W

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
