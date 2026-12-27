module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinCrown

/-!
# Regularity and payment on star slots

These facts are independent of Works and lifts of operations.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open P2 SharedCat QSlot

variable {C : Context} {W : WX C}
variable {w : W.α → Wrd W.I}

namespace Pose.Lays

variable {X : W.α → Ribbon} {p : W.Pose}
variable (hx : p.Lays X)

theorem spokes (hw : W.Valid w) :
    W.station.Slot hx.box.ps w := by
  exact hx.grove_spokes hw

theorem solid : hx.box.toTray.Solid := hx.spokes hx.valid_word

theorem spokes_pinCut (hw : W.Valid w) (i) (c : Cut W.P) :
    W.station.Slot (LegTwist.pinCut i c :: hx.box.ps) w := by
  exact hx.grove_pinCut hw i c

theorem spokes_pole (hw : W.Valid w) (i c) :
    W.station.Slot (W.poleCut i c :: hx.box.ps) w :=
  hx.spokes_pinCut hw i (W.batch c)

theorem spokes_pin (hw : W.Valid w) (i v t) :
    W.station.Slot (W.pin i v t :: hx.box.ps) w := by
  rw [W.pin_eq_poleCut]
  exact hx.spokes_pole hw ..

theorem spokes_mark (hw : W.Valid w) (v t) :
    W.station.Slot (W.pin p.root v t :: hx.box.ps) w :=
  hx.spokes_pin hw _ v t

end Pose.Lays

theorem edgeRulesG (W : WX C) (g) {w} (hw : W.Valid w) :
    W.EdgeRules (W.XG g w) := by
  exact W.grove_edgeRules g hw

theorem edgeRules (W : WX C) {w} (hw : W.Valid w) :
    W.EdgeRules (W.station.X w) :=
  W.edgeRulesG _ hw

namespace Pose.Lays

variable {X : W.α → Ribbon} {p : W.Pose}
variable (hx : p.Lays X)

theorem reg (hw : W.Valid w) {s d} (h : W.Pins s d) :
    Reg (W.station.slot w hx.box.ps) d := by
  induction h with
  | zero => exact reg_zero _
  | poleCut => exact (hx.spokes_pole hw ..).reg.head
  | add _ _ r t => exact r.add t

theorem Bank.credit_spokes {hx : p.Lays X} (hw : W.Valid w) {d}
    (h : hx.Bank (W.station.X w) d) :
    Sat.Credit (W.station.slot w hx.box.ps) d :=
  h.credit (fun _ => hx.reg hw)

end Pose.Lays

end BSD.P4.WX

namespace BSD.P4.Spoke.Ctrl

open P2 SharedCat QSlot

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}
variable {u : W.α → Spoke} (hu : Spoke.Ctrl W.b.u u) (hw : W.Valid w)
include hw

lemma gate_pinCut (i j k) (c : Cut W.P) :
    W.station.Slot (LegTwist.pinCut k c :: (hu.gate i j).cuts W.dial) w := by
  exact WX.grove_gate_pinCut hu hw i j k c

lemma reg_gate (i j) {s d} (h : W.Pins s d) :
    Reg (W.station.slot w ((hu.gate i j).cuts W.dial)) d := by
  induction h with
  | zero => exact reg_zero _
  | @poleCut k _ a => exact (hu.gate_pinCut hw i j k (W.batch a)).reg.head
  | add _ _ r t => exact r.add t

variable {i j : W.I} {a b : W.Cap}

lemma credit_gate
    (same : i = j → a ≤ b)
    (move : i ≠ j → ∀ k v, (u k).Buys v (a k v) (b k v)) :
    Sat.Credit (W.station.slot w ((hu.gate i j).cuts W.dial))
      (W.pole j b - W.pole i a) :=
  (W.edgeRules hw).credit_gate hu same move

lemma credit_edge (ne : i ≠ j) (move : ∀ k v, (u k).Buys v (a k v) (b k v)) :
    Sat.Credit (W.station.slot w ((Gate.edge i j hu.seamCut).cuts W.dial))
      (W.pole j b - W.pole i a) := by
  rw [← hu.gate_move ne]
  exact hu.credit_gate hw (fun e => (ne e).elim) (fun _ => move)

end BSD.P4.Spoke.Ctrl

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable (hw : W.Valid w) (h : ∀ i, (X i).Switch (Y i))
variable {a b : W.Cap} (pay : ∀ i, (X i).Pays (Y i) (a i) (b i))
include hw h pay

lemma credit_gate :
    Sat.Credit (W.station.slot w ((hy.gate p).cuts W.dial))
      (hy.top b - hx.top a - W.pole q.root (hx.ticket hy)) := by
  have hb : Sat.Credit (W.station.slot w ((hy.gate p).cuts W.dial))
      (W.pole q.root (b - hx.ticket hy) - W.pole p.root a) := by
    apply (hy.edge p).credit_gate hw
    · intro e i v
      simp only [P2.Ctrl.sub_apply,hx.ticket_eq_charge i hy (h i).star]
      exact (pay i v).same ((hx.root_eq_root i hy.toFits).mpr e)
    · intro n i v
      have n' := (hx.root_eq_root i hy.toFits).not.mpr n
      simp only [P2.Ctrl.sub_apply,hx.ticket_eq_charge i hy (h i).star]
      rw [hx.edge_eq_connector i (h i).star,P3.Stars.Aster.connector_move n']
      exact (pay i v).move n'
  apply hb.mono
  rw [map_sub,top,top]
  have le := (hx.twist_le_iff hy.toSample).mpr fun i => (h i).base
  refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (add_le_add_left le _) _) _)
  exact le_of_eq (by abel)

lemma credit_switch [Nonempty W.α] :
    Sat.Credit (W.station.slot w hy.box.ps)
      (hy.top b - hx.top a - W.pole q.root (hx.ticket hy)) :=
  (hx.switch_bank hy (W.edgeRules hw) h pay).credit_spokes hw

end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)

/-- Old spokes vanish, at the sensor tests. -/
theorem spokes_restr_probe
    (le : ∀ i, (X i).star ≤ (Y i).star) (s : W.Probe) :
    s.sense.Restr (s.cuts W.dial hx.box.ps) (s.cuts W.dial hy.box.ps) := by
  exact hx.crown_probe hy s (le _)

/-- The old spokes vanish on the new slot. -/
theorem spokes_restr
    (le : ∀ i, (X i).star ≤ (Y i).star) (hw : W.Valid w) :
    QSlot.Restr (W.station.X w) hx.box.ps hy.box.ps := by
  exact hx.crown hy le hw

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
