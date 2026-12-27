module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TaggedMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep

/-!
# Movement on a pair of legs at light budgets

`w : W.Waltz`: two bead specifications on different axes.
`w.moveVP j`: rational movement from an invoice, in bead gauges.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Bead

variable {C : Context} (W : WX C)

/-- A bead parameter on a limb. -/
structure Dance where
  l : W.b.Light
  L : W.Limb
  x : L.I
  s : Spec
  n : ℕ

/-- Pair of legs. -/
structure Waltz where
  a : W.Dance
  b : W.Dance
  apart : a.L.Apart b.L
  disj : Disjoint (Set.range a.L.e) (Set.range b.L.e)

variable {W}
namespace Dance

variable (a : W.Dance)

abbrev y := a.L.e a.x
abbrev c := a.s.hi
abbrev bead := a.L.wx.beadAt a.x a.s
abbrev ps := [a.L.wx.beadCut a.l a.x a.s a.n]
abbrev tray0 := a.L.wx.shelf a.ps 1
abbrev tray (V : Primary) := a.L.wx.shelf a.ps (a.L.wx.voice V a.x a.c)

lemma tag : a.L.wx.Tagged a.ps a.x a.c := a.L.wx.bead_tagged ..

local notation "AQ" => Glass.rat C.R

lemma blank0 : a.tray0.BlankG AQ := a.tag.blank a.L.wx.one_ok
lemma blank (V) : (a.tray V).BlankG AQ := a.tag.blank (a.L.wx.voice_ok V _ _ a.l)

abbrev S := a.L.wx.beadVP a.l a.x a.s 1 AQ a.n
abbrev D (V) := a.L.wx.beadVP a.l a.x a.s (plus V a.c) AQ a.n

abbrev r0 : RepAt (a.tray0.slotG AQ) (LegTwist.base a.L.wx.ref) a.S :=
  a.L.wx.aqBeadRep a.x a.s a.l 1 a.n

abbrev r (V) : RepAt ((a.tray V).slotG AQ) (LegTwist.base a.L.wx.ref) (a.D V) :=
  a.L.wx.aqBeadRep a.x a.s a.l (plus V a.c) a.n

end Dance

namespace Waltz
local notation "AQ" => Glass.rat C.R
variable (w : W.Waltz)

abbrev l := w.a.l

lemma ne : w.a.y ≠ w.b.y :=
  fun h => Set.disjoint_left.mp w.disj ⟨_,rfl⟩ ⟨_,h.symm⟩

lemma disjoint (i) : Disjoint (w.a.bead i).support (w.b.bead i).support :=
  (w.apart i).mono (beadAt_support ..) (beadAt_support ..)

abbrev ps := w.a.ps.map w.a.L.step.tm.cut ++ w.b.ps.map w.b.L.step.tm.cut

lemma ps_pair : w.ps =
    [W.beadCut w.l w.a.y w.a.s w.a.n, W.beadCut w.l w.b.y w.b.s w.b.n] :=
  congrArg₂ (fun p q => [p,q]) (w.a.L.step.tm_beadCut ..) (w.b.L.step.tm_beadCut ..)

lemma forest : W.Forest true w.ps :=
  w.a.L.forest_join w.b.L w.disj w.a.tag.forest w.b.tag.forest

lemma tagL : W.Tagged w.ps w.a.y w.a.c :=
  w.a.tag.step w.a.L.step (List.subset_append_left _ _) w.l w.forest

lemma tagR : W.Tagged w.ps w.b.y w.b.c :=
  w.b.tag.step w.b.L.step (List.subset_append_right _ _) w.l w.forest

-- Use exactly this spelling of the degree (base plus base), not
-- a def wrapping it: expensive defeq!
local notation "dd" =>
  w.a.L.joinMap w.b.L (LegTwist.base w.a.L.wx.ref) (LegTwist.base w.b.L.wx.ref)

abbrev base := W.shelf w.ps 1
abbrev src (V) := W.shelf w.ps (W.voice V w.a.y w.a.c)
abbrev dst (V) := W.shelf w.ps (W.voice V w.b.y w.b.c)

lemma base_blank : w.base.BlankG AQ := w.tagL.blank W.one_ok
lemma src_blank (V) : (w.src V).BlankG AQ := w.tagL.blank (W.voice_ok V _ _ w.l)
lemma dst_blank (V) : (w.dst V).BlankG AQ := w.tagR.blank (W.voice_ok V _ _ w.l)

/-! Weft geometry. -/

local notation "L" => w.a.L
local notation "M" => w.b.L

theorem peel0 : (L).PeelTray M w.a.tray0 w.b.tray0 w.base :=
  ⟨⟨w.apart,rfl,rfl⟩,List.Perm.refl _⟩

theorem peel0' : (M).PeelTray L w.b.tray0 w.a.tray0 w.base :=
  ⟨⟨w.apart.symm,rfl,rfl⟩,List.perm_append_comm⟩

theorem peelL (V) : (L).PeelTray M (w.a.tray V) w.b.tray0 (w.src V) :=
  ⟨⟨w.apart,rfl,rfl⟩,List.Perm.refl _⟩

theorem peelR (V) : (M).PeelTray L (w.b.tray V) w.a.tray0 (w.dst V) :=
  ⟨⟨w.apart.symm,rfl,rfl⟩,List.perm_append_comm⟩

abbrev w0 := w.peel0.qWeft w.a.blank0 w.b.blank0 w.base_blank

lemma swap_w0 : w.w0.swap = w.peel0'.qWeft w.b.blank0 w.a.blank0 w.base_blank := by
  rfl

abbrev wL (V) := (w.peelL V).qWeft (w.a.blank V) w.b.blank0 (w.src_blank V)
abbrev wR (V) := ((w.peelR V).qWeft (w.b.blank V) w.a.blank0 (w.dst_blank V)).swap

/-! Gauge on joint sections. -/

abbrev tx := w.apart.tensorG AQ

abbrev r0 : RepAt (w.base.slotG AQ) dd (w.tx.obj w.a.S w.b.S) :=
  w.a.r0.viaStack w.w0.stack w.b.r0

abbrev rL (V) : RepAt ((w.src V).slotG AQ) dd (w.tx.obj (w.a.D V) w.b.S) :=
  (w.a.r V).viaStack (w.wL V).stack w.b.r0

abbrev rR (V) : RepAt ((w.dst V).slotG AQ) dd (w.tx.obj w.a.S (w.b.D V)) :=
  w.a.r0.viaStack (w.wR V).stack (w.b.r V)

/-! Movement. -/

abbrev Ticket (V) := W.Invoice w.ps V w.a.y w.b.y w.a.c w.b.c

theorem ticket (V) : Nonempty (w.Ticket V) :=
  Invoice.nonempty w.tagL w.tagR w.ne V

variable {V : Primary}

def moveVP (j : w.Ticket V) : w.tx.obj (w.a.D V) w.b.S ⟶ w.tx.obj w.a.S (w.b.D V) :=
  (w.rL V).send (w.rR V) ((Γmap (j.move .solo)).app dd)

theorem moveVP_rel (j : w.Ticket V) :
    (w.rL V).Rel (w.rR V) ((Γmap (j.move .solo)).app dd) (w.moveVP j) :=
  RepBy.rel_send ..

abbrev moveMatrix (j : w.Ticket V) (i : W.α) :
    Matrix
      (((w.a.bead i).S w.a.n).shape * ((w.b.bead i).D V w.b.n).shape : Log.Shape)
      (((w.a.bead i).D V w.a.n).shape * ((w.b.bead i).S w.b.n).shape : Log.Shape)
      C.R.W.AQ :=
  ((w.moveVP j).raw i).matrix

end Waltz
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
