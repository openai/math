module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Recorder

/-! Canonical decoder (unsealed by `DecodeAccess`). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section Decoder
namespace BSD.P3.Raw.Cabin

noncomputable def decoder {C : BSD.P4.Context} (b : Cabin C) : b.Decoder := by
  exact b.recorder

end BSD.P3.Raw.Cabin
end Decoder
@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin

open P2 P4

variable {C : Context} {b : Cabin C} {a : Spokes} {D : Sheet C}

abbrev Room.rectSec (h : b.Room D) (M) :
    b.val M (b.cover D) ≅ D.W.obj M.obj :=
  b.decoder.rectangle h M

namespace Covers

variable (h : b.Covers D a) (M : FAb)

/-- From sections with arbitrary meromorphic top, to the wide total. -/
abbrev send (o : Ceiling) :
    b.val M (b.upper D a o) ⟶ (D.wide a M).total :=
  b.decoder.transmit h M o

/-- Particularly, from regular sections. -/
abbrev sendPage :
    b.val M (b.page D a) ⟶ (D.wide a M).total :=
  b.decoder.straight h M

/-- Identification on marked slots. -/
abbrev tape (v : Place ℚ) (k l : ℝ) :
    b.val M (b.slice D a v k l) ≅ ((D.wide a M).band v).B k l :=
  b.decoder.window h M v k l

/-- Regular sends use the upper send at zero. -/
lemma sendPage_def :
    h.sendPage M = b.res M (b.page_le_upper D a) ≫ h.send M 0 := rfl

lemma isIso_page_upper :
    IsIso (b.res M (b.page_le_upper D a)) :=
  (Folio.sends _ (b.page_le_upper D a)).res_iso (Folio.sends _ (b.upper_le_page D a))

end Covers
end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw.Sheet

open P4 Common

def trigger {C : Context} (D : Sheet C) (a : Spokes) (M : FAb) :
    D.W.obj M.obj ⟶ (D.wide a M).total :=
  (D.seed a).app M ≫ ((D.wide a M).mero (Splaces ℚ ∅)).arrow

end BSD.P3.Raw.Sheet

end
end OAI.NumberTheory.BirchSwinnertonDyer
