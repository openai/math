module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tempo

/-!
# The local trial

First of the two certifications of actual pinned data. Arithmetic side.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory P4 Common.Hodge

namespace Setting

open Log P3.Vol
variable (s : Setting)

/-- Raw arithmetic matrix. -/
abbrev rawBill : s.SA ⥤ Raw s.W.Λ :=
  s.report ⋙ Wallet.bill s.W ⋙ Raw.baseChange s.W.aqΛ

/-- Duty by arithmetic tameness with logarithmic digit parameter. -/
abbrev duty : Duty s.SA where
  cheap f := s.W.tameΛ.GoodMap digitParam (fun n => s.rawBill.map (f n))

end Setting

variable {s : Setting}

/-- Local trial, calibrating the crystalline comparison on the reference
pin. The certification exhibits an actual singleton-local crystalline
basis at tower level. -/
structure Trial (y : s.SeatPlan) {E : Type*} [Category* E] [Preadditive E] (H : s.SA ⥤ E) where
  handle : Handle y
  test : Glass handle.ledger H s.duty
  acts (a) : test.Compatible (handle.op a)
  compass : Compass s (s.report.obj handle.ledger.pin)
    (s.report.map test.frob) (fun a => s.report.map (handle.op a).pin)
  moved : Moved s handle.ledger.pin test.frob (fun a => (handle.op a).pin)

def Tested (y : s.SeatPlan) : Prop :=
  ∃ (E : Type 1) (_ : Category.{1} E) (_ : Preadditive E)
    (H : s.SA ⥤ E), H.Additive ∧ H.Faithful ∧ Nonempty (Trial y H)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
