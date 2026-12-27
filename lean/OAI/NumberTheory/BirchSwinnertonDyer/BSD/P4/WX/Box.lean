module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend

/-!
# Geometry of window trays and boxes

A tray is a word with an ordered list of cuts (in budgeted families);
a box adds an evaluation twist. A box has one global TCell address at
each index, inflating the total twist passively and extending cuts by zero.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace WX

variable {C : Context} (W : WX C)

abbrev P := Ctrl W.b.u Pole
abbrev S := Ctrl W.b.u Seam
abbrev L := ClosedLeg W.b
abbrev T := TTb W.b W.I

abbrev ref : W.P := Ctrl.const _ C.R.ref

/-- Word family with cuts. -/
@[ext] structure Tray where
  w : W.α → Wrd W.I
  ps : List (Cut W.T)

/-- Tray with evaluation twist. -/
@[ext] structure Box extends W.Tray where
  d : W.T

variable (i : W.α)

/-- Absolute placement of twists. -/
def stamp : TMap W.T (TT ℝ) :=
  (TMap.ofHom (LegTwist.evalHom _ i)).trans
    (LegTwist.inflateTMap C.R.ref (W.k i))

theorem stamp_apply (d : W.T) :
    W.stamp i d = (d.eval i).inflate C.R.ref (W.k i) := rfl

theorem stamp_lin (d : W.T) :
    (W.stamp i).lin d = (d.eval i).extend (W.k i) := rfl

theorem live_stamp (d : W.T) : (W.stamp i d).live C.R.ref ⊆ W.range i :=
  LegTwist.live_inflate_subset ..

theorem live_stamp_lin (d : W.T) : ((W.stamp i).lin d).live 0 ⊆ W.range i :=
  LegTwist.live_extend_subset ..


@[simp] theorem restrict_stamp (d : W.T) :
    (W.stamp i d).restrict (W.k i) = d.eval i :=
  LegTwist.restrict_inflate ..

@[simp] theorem restrict_stamp_lin (d : W.T) :
    ((W.stamp i).lin d).restrict (W.k i) = d.eval i :=
  LegTwist.restrict_extend ..

variable {W} {d e : W.T}

theorem le_iff_stamp :
    d ≤ e ↔ ∀ i, W.stamp i d ≤ W.stamp i e := by
  rw [LegTwist.le_iff_eval]
  simp only [stamp_apply, LegTwist.inflate_le_inflate_iff]

theorem le_iff_stamp_lin :
    d ≤ e ↔ ∀ i, (W.stamp i).lin d ≤ (W.stamp i).lin e := by
  rw [LegTwist.le_iff_eval]
  simp only [stamp_lin, LegTwist.extend_le_extend_iff]

theorem stamp_ext (h : ∀ i, W.stamp i d = W.stamp i e) : d = e :=
  le_antisymm (le_iff_stamp.mpr fun i => (h i).le) (le_iff_stamp.mpr fun i => (h i).ge)

theorem stamp_lin_ext (h : ∀ i, (W.stamp i).lin d = (W.stamp i).lin e) : d = e :=
  le_antisymm (le_iff_stamp_lin.mpr fun i => (h i).le) (le_iff_stamp_lin.mpr fun i => (h i).ge)

theorem stamp_cut_ext {p q : Cut W.T} (h : ∀ i, (W.stamp i).cut p = (W.stamp i).cut q) :
    p = q :=
  Subtype.ext (stamp_lin_ext (fun i => congrArg Subtype.val (h i)))

namespace Tray

variable (x : W.Tray) (p : Cut W.T)

/-- Box at the given twist. -/
abbrev box (d : W.T) : W.Box := ⟨x,d⟩


def stampW (j : W.α) : Wrd ℝ := (x.w j).reaxis (W.k j)

def stampCuts (j : W.α) : Multiset (Cut (TT ℝ)) := x.ps.map (W.stamp j).cut

/-- Add a cut at the head of the list. -/
@[instance_reducible] def cut : W.Tray where
  w := x.w
  ps := p :: x.ps

@[simp] theorem cut_w : (x.cut p).w = x.w := rfl

@[simp] theorem cut_ps : (x.cut p).ps = p :: x.ps := rfl

@[simp] theorem cut_stampW : (x.cut p).stampW i = x.stampW i := rfl

@[simp] theorem cut_stampCuts :
    (x.cut p).stampCuts i = (W.stamp i).cut p ::ₘ x.stampCuts i := rfl

end Tray

namespace Box

variable (x : W.Box)

/-- Absolute address of this box at an index. -/
@[instance_reducible] def addr (j : W.α) : TCell where
  w := x.stampW j
  ps := x.stampCuts j
  d := W.stamp j x.d

@[simp] theorem addr_w : (x.addr i).w = x.stampW i := rfl

@[simp] theorem addr_ps : (x.addr i).ps = x.stampCuts i := rfl

@[simp] theorem addr_d : (x.addr i).d = W.stamp i x.d := rfl

theorem fits : (x.addr i).Fits C.R.ref (W.range i) where
  w := by
    simp only [addr_w, Tray.stampW, WW.axes_reaxis]
    exact Set.image_subset_range _ _
  ps p hp := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (show p ∈ x.ps.map (W.stamp i).cut from hp)
    exact W.live_stamp_lin i q
  d := W.live_stamp i _


variable (e : W.T) (p : Cut W.T)

@[instance_reducible] def shift : W.Box :=
  { x with d := x.d + e }

@[instance_reducible] def cut : W.Box :=
  (x.toTray.cut p).box x.d

@[simp] theorem shift_toTray : (x.shift e).toTray = x.toTray := rfl

@[simp] theorem shift_d : (x.shift e).d = x.d + e := rfl

@[simp] theorem cut_toTray : (x.cut p).toTray = x.toTray.cut p := rfl

@[simp] theorem cut_d : (x.cut p).d = x.d := rfl

@[simp] theorem cut_addr :
    (x.cut p).addr i = (x.addr i).cut ((W.stamp i).cut p) := rfl

@[simp] theorem shift_addr :
    (x.shift e).addr i = (x.addr i).shift ((W.stamp i).lin e) :=
  TCell.ext rfl rfl ((W.stamp i).add ..)

end Box

namespace Tray
variable (x : W.Tray) (d : W.T)

@[simp] theorem box_toTray : (x.box d).toTray = x := rfl

@[simp] theorem box_d : (x.box d).d = d := rfl

end Tray
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
