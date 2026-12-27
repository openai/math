module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ProbeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Apart.StackAccessor

/-!
# Sensor compatibility

Leg scans respect reduction at a probe, step, stacking.
The three comparisons are `red`, `push_txn` and `stacks_chart`.

Also at slots: reduction and stepping. (`Spectator` develops
stacking further.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

/-- Powers comparison. -/
theorem red {x} (hx : W.Valid x) (s : W.Probe) {m} (h : m ≤ s.n) :
    (W.scan hx).Red s h (s.sense.red h (x s.i)) := by
  exact scan_red hx s h

variable {W} {V : WX C}

theorem Step.push_txn (s : W.Step V) {x y}
    (hx : W.Valid x) (hy : V.Valid y) (e : s.word x = y) (t : V.Probe) :
    (W.scan hx).Push (V.scan hy) (s.txnToG (.clear _) hx e)
      (s.probe t) t (s.probeTxn t e) := by
  exact s.push_rawTxn hx hy e t

theorem Limb.Apart.stacks_chart {L M : V.Limb} (h : L.Apart M) {x y z}
    (hx : L.wx.Valid x) (hy : M.wx.Valid y) (hz : V.Valid z)
    (e : L.joinWord M x y = z) (t : V.Probe) :
    (L.wx.scan hx).Stacks (M.wx.scan hy) (V.scan hz)
      (h.chart hx hy e) (L.probe t) (M.probe t) t (h.probeChart t e) := by
  rw [chart_eq]; exact (h.chartPack hx hy e).property hz t

namespace Tray

variable (x : W.Tray) (s : W.Probe)

/-- Sensor slot. -/
abbrev probeSlot := s.sense.slot (x.w s.i) (s.cuts W.dial x.ps)

abbrev Solid.test {x : W.Tray} (h : x.Solid) (s : W.Probe) :
    Txn (Obj.change s.change) (s.tw W.dial) x.slot (x.probeSlot s) :=
  h.scan.test s

variable {x}

namespace Solid

theorem red_descends (h : x.Solid) {m} (hm : m ≤ s.n) :
    (s.sense.red hm (x.w s.i)).Descends (s.cuts W.dial x.ps) (s.cuts W.dial x.ps) :=
  (s.sense.red hm (x.w s.i)).descends (.id _)
    ((W.scan h.valid).pmSense s).toIsWeak
    ((W.scan h.valid).pmSense (s.power m)).toIsWeak
    ((W.scan h.valid).pmSense s).conc_high
    (h.regSense s) (h.regSense (s.power m)) (fun _ => by simp)

abbrev redSlot (h : x.Solid) {m} (hm : m ≤ s.n) :
    Txn (Obj.change (s.sense.redOver hm)) (.id _)
      (x.probeSlot s) (x.probeSlot (s.power m)) :=
  (s.sense.red hm _).qslot (h.red_descends s hm)

theorem red (h : x.Solid) {m} (hm : m ≤ s.n) :
    h.scan.Red s hm (h.redSlot s hm) :=
  (W.red h.valid s hm).qslot h.reg h.regSense _

end Solid
end Tray

namespace Step

variable (s : W.Step V) {x : W.Tray} {y : V.Tray}
    (hx : x.Solid) (hy : y.Solid) (e : s.MatchTray x y) (t : V.Probe)

include hx hy in
theorem descends_probe :
    (s.probeTxn t e.w).Descends ((s.probe t).cuts W.dial x.ps) (t.cuts V.dial y.ps) :=
  (s.probeTxn t e.w).descends (s.push_txn hx.valid hy.valid e.w t).rays'
    ((W.scan hx.valid).pmSense _).toIsWeak ((V.scan hy.valid).pmSense _).toIsWeak
    ((W.scan hx.valid).pmSense _).conc_high (hx.regSense _) (hy.regSense _)
    (fun _ => (e.probe_ps t).symm.mem_iff)

/-- Step comparison at sensor slots. -/
abbrev probeSlotTxn :
    Txn (Obj.change (s.probePull t)) (s.probeTM t)
      (x.probeSlot (s.probe t)) (y.probeSlot t) :=
  (s.probeTxn t e.w).qslot (s.descends_probe hx hy e t)

theorem push_slotTxn :
    hx.scan.Push hy.scan (s.slotTxnG hx.blank hy.blank e)
      (s.probe t) t (s.probeSlotTxn hx hy e t) :=
  (s.push_txn hx.valid hy.valid e.w t).qslot
    hx.reg hx.regSense hy.reg hy.regSense _ _

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
