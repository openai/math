module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ToGlass

/-!
# The leg station

Operations here use `XG (.clear _)`, as in `Box.sec`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat

variable {C : Context} (W : WX C)

noncomputable def scan {w} (hw : W.Valid w) :
    Scan W.dial (W.XG (.clear _) w) (fun s => s.sense.X (w s.i)) := by
  exact (scanPack hw).val

/-- Word operation station at a window. -/
@[expose] def station : Station C.R W.B W.dial where
  Valid := W.Valid
  X := W.XG (.clear _)
  scan := W.scan

lemma station_X (w) : W.station.X w = W.XG (.clear _) w := rfl
lemma station_valid (w) : W.station.Valid w ↔ W.Valid w := .rfl
lemma station_scan {w} (h : W.Valid w) : W.station.scan h = W.scan h := rfl

variable {W}

/-- Stronger than Blank: also record regularity at every sensor test. -/
abbrev Tray.Solid (x : W.Tray) : Prop :=
  W.station.Slot x.ps x.w

lemma Tray.Solid.blank {x : W.Tray} (h : x.Solid) : x.Blank :=
  ⟨h.valid, h.reg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
