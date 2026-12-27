module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool.SpoolStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.BillStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadLens

/-!
# Waltz at light budgets: reduction to bounded budgets

Reindex to a single-index window (a spot). Representatives match on each leg
and so too on their joint tensor. Hence ink, in particular movement,
is compatible.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Bead

variable {C : Context} {W : WX C}
local notation "AQ" => Glass.rat C.R

lemma spot_bounded (i : W.α) : (W.spot i).b.Bounded := by
  let : Finite (W.spot i).α := by change Finite Unit; infer_instance
  exact (W.spot i).b.bounded_finite

/-- Reindex a dance, as by magnifying the budget or restricting to a spot. -/
structure Reprise (W : WX C) where
  β : Type
  r : β → W.α
  b : Budget β
  le : (W.b.comp r).LinLe b
  light : b.Light

abbrev Reprise.wx (z : W.Reprise) := W.pull z.r z.b

abbrev Reprise.step (z : W.Reprise) : W.Step z.wx := W.pullStep z.r z.b z.le

abbrev spotReprise (W : WX C) (i : W.α) : W.Reprise :=
  ⟨Unit,fun _ => i,(W.spot i).b,(W.spotStep i).linLe,(spot_bounded i).light⟩

namespace Dance
variable (a : W.Dance) (t : W.Reprise)

abbrev trayWord (w : Wrd Unit) := a.L.wx.beadTray a.l a.x a.s w a.n
abbrev obj (w : Wrd Unit) := a.L.wx.beadVP a.l a.x a.s w AQ a.n

def spool (w : Wrd Unit) : Spool AQ (a.trayWord w) (LegTwist.base a.L.wx.ref) (a.obj w) :=
  ⟨a.L.wx.beadTray_blankG _ _ _ _ _ a.L.wx.loose_rat, a.L.wx.aqBeadRep a.x a.s a.l w a.n⟩

abbrev scalar : Spool AQ a.tray0 (LegTwist.base a.L.wx.ref) a.S := a.spool 1

abbrev player (V) : Spool AQ (a.tray V) (LegTwist.base a.L.wx.ref) (a.D V) := a.spool (plus V a.c)

abbrev pull : t.wx.Dance where
  L := t.step.lift a.L
  x := a.x
  s := a.s
  l := t.light
  n := a.n

abbrev link : t.step.Link a.L (a.pull t).L := t.step.link a.L

local notation "s" => Step.Link.step (a.link t)
local notation "b" => a.pull t

lemma match_spool (w) : Match s (a.spool w) ((b).spool w) :=
  ⟨(s).match_beadTray .., (s).tm_base, Spool.ext <|
    ((a.L.wx.beadBox_calibrated a.l a.x a.s w a.n a.L.wx.loose_rat).step
        ((s).match_beadBox ..) ((b).spool w).blank).unique
      ((b).L.wx.beadBox_calibrated (b).l (b).x (b).s w (b).n (b).L.wx.loose_rat)⟩

lemma match_scalar : Match s a.scalar (b).scalar := a.match_spool t 1

lemma match_player (V) : Match s (a.player V) ((b).player V) := a.match_spool t (plus V a.c)

end Dance

namespace Waltz
variable (w : W.Waltz) (t : W.Reprise)
local notation "s" => t.step

abbrev pull : t.wx.Waltz where
  a := w.a.pull t
  b := w.b.pull t
  apart := (s).apart_lift w.apart
  disj := w.disj

lemma pull_perm : (w.ps.map (s).tm.cut).Perm (w.pull t).ps := by
  rw [ps_pair,ps_pair,List.map_cons,List.map_cons,
    (s).tm_beadCut _ _ _ (w.pull t).l,(s).tm_beadCut _ _ _ (w.pull t).l]
  exact .refl _

def pull_ticket {V} (j : w.Ticket V) : (w.pull t).Ticket V :=
  j.step s (w.pull_perm t) (w.pull t).l (w.pull t).forest

abbrev left (V) := (w.a.player V).pair w.b.scalar (w.wL V)
abbrev right (V) := w.a.scalar.pair (w.b.player V) (w.wR V)

lemma pull_left (V) : Match s (w.left V) ((w.pull t).left V) :=
  match_pair (w.a.link t) (w.b.link t) (w.a.match_player t V) (w.b.match_scalar t)
    (w.wL V) ((w.pull t).wL V) ⟨rfl, w.pull_perm t⟩
    (by rintro _ _ _ _ _ rfl rfl; rfl)

lemma pull_right (V) : Match s (w.right V) ((w.pull t).right V) :=
  match_pair (w.a.link t) (w.b.link t) (w.a.match_scalar t) (w.b.match_player t V)
    (w.wR V) ((w.pull t).wR V) ⟨rfl, w.pull_perm t⟩
    (by rintro _ _ _ _ _ rfl rfl; rfl)

lemma as_ink {V} (j : w.Ticket V) :
    w.moveVP j = (w.left V).ink (w.right V) (j.move .solo) := by rfl

lemma pull_move {V} (j : w.Ticket V) :
    (w.pull t).moveVP (w.pull_ticket t j) = ((s).pullG AQ).map (w.moveVP j) := by
  rw [as_ink,as_ink]
  exact (w.pull_left t V).ink (w.pull_right t V)
    (j.step_move _ (w.pull_perm t) (w.pull t).l (w.pull t).forest)

lemma pull_matrix {V} (j : w.Ticket V) (i : t.β) :
    (w.pull t).moveMatrix (w.pull_ticket t j) i = w.moveMatrix j (t.r i) := by
  rw [moveMatrix,pull_move]
  rfl

end Waltz
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
