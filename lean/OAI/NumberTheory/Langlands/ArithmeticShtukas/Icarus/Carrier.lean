module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Chart
public import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Ambient carrier for a single Raw Year

Assume the grade is presented as an interval by a Coat (B→A←V)
and B, the ambient grade, uses global wires H. Each car is through
a spectator Y, so its target is Y⊗H. Expose high/low markers on H
and on this slot; high tested by a passive obstruction `stop`.

Working on global assets lets us present each player and the coordinate
of the denominator right through EP and Slot wash.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

/-- A leg of a Coat, in passive K-coordinates or evaluated in some eye. -/
structure Leg {N : Ac} (B A V : N) where
  π : Mor B A
  i : Mor V A
  σ : Mor A B
  ρ : Mor A V
  σπ : σ ≫ₐ π = aid A
  iρ : i ≫ₐ ρ = aid V

namespace Leg

variable {N C : Ac} {B A V : N} (g : Leg B A V)

def map (F : AF N C) : Leg (F B) (F A) (F V) where
  π := F.map g.π
  i := F.map g.i
  σ := F.map g.σ
  ρ := F.map g.ρ
  σπ := by rw [← F.map_seq, g.σπ, F.map_aid]
  iρ := by rw [← F.map_seq, g.iρ, F.map_aid]

abbrev pre {B'} (e : IsoA B' B) : Leg B' A V where
  π := e.hom ≫ₐ g.π
  i := g.i
  σ := g.σ ≫ₐ e.inv
  ρ := g.ρ
  σπ := by rw [Mor.seq_assoc, ← Mor.seq_assoc e.inv, e.inv_hom]; simpa using g.σπ
  iρ := g.iρ

def lift : Mor V B := g.i ≫ₐ g.σ
def down : Mor B V := g.π ≫ₐ g.ρ
def stop : Mor B A := g.π ≫ₐ (aid _ - g.ρ ≫ₐ g.i)
def fix : Mor B B := aid _ - g.stop ≫ₐ g.σ

theorem lift_π : g.lift ≫ₐ g.π = g.i := by rw [lift, Mor.seq_assoc, g.σπ]; simp

theorem map_stop (F : AF N C) : F.map g.stop = (g.map F).stop := by
  simp [map, stop]

theorem pre_stop {B'} (e : IsoA B' B) : (g.pre e).stop = e.hom ≫ₐ g.stop := Mor.seq_assoc ..

theorem fix_π : g.fix ≫ₐ g.π = g.down ≫ₐ g.i := by
  rw [fix, down, Mor.sub_seq, Mor.seq_assoc, g.σπ, stop, Mor.seq_sub]
  simp [Mor.seq_assoc]

theorem zero_stop {Z} (u : Mor Z B) (v : Mor Z V)
    (h : u ≫ₐ g.π = v ≫ₐ g.i) : u ≫ₐ g.stop = 0 := by
  rw [stop, ← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_sub g.i,
    ← Mor.seq_assoc g.i, g.iρ]
  simp

theorem σ_stop : g.stop ≫ₐ g.σ ≫ₐ g.stop = g.stop := by
  have h := g.zero_stop _ _ g.fix_π
  rw [fix, Mor.sub_seq, Mor.seq_assoc] at h
  simpa using (sub_eq_zero.mp h).symm

variable [Abel N]

abbrev lo := g.π.ker
abbrev hi := g.stop.ker

theorem lo_le_hi : g.lo ≤ g.hi := Mor.ker_le_seq ..

theorem mem_hi {x} : x ∈ g.hi ↔ g.i (g.down x) = g.π x := by
  simp [hi, Mor.mem_ker, stop, down, sub_eq_zero]
  exact eq_comm

theorem hi_iff {x} : x ∈ g.hi ↔ ∃ y, g.i y = g.π x := by
  rw [mem_hi]
  refine ⟨fun h => ⟨_,h⟩, ?_⟩
  rintro ⟨y,e⟩
  rw [down, Mor.seq_apply, ← e, ← Mor.seq_apply g.i, g.iρ]
  simp

theorem down_eq {x y} (e : g.i y = g.π x) : g.down x = y := by
  rw [down, Mor.seq_apply, ← e, ← Mor.seq_apply g.i, g.iρ]
  simp

theorem pre_lo {B'} (e : IsoA B' B) : (g.pre e).lo = e.hom.pull g.lo :=
  Mor.ker_seq ..

theorem pre_hi {B'} (e : IsoA B' B) : (g.pre e).hi = e.hom.pull g.hi := by
  rw [hi, pre_stop, Mor.ker_seq]

end Leg

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

structure Carrier (x : Costume E S) (a : S.Record) (H : Grade → K) where
  c : Coat (x.gear a)
  page (g) : IsoA (x.wire (H g)) (c.B.v g)

namespace Carrier

variable {x : Costume E S} {a : S.Record} {H : Grade → K}
variable (c : Carrier x a H) (v : x.View) (Y : K) (g : Grade)

abbrev leg : Leg (x.wire (H g)) (c.c.A.v g) ((x.gear a).v g) where
  π := (c.page g).hom ≫ₐ c.c.π.app g
  σ := c.c.σ g ≫ₐ (c.page g).inv
  i := c.c.i.app g
  ρ := c.c.ρ g
  σπ := by simp [c.c.σπ]
  iρ := c.c.iρ g

abbrev slot := ((c.leg g).map (tLeft (x.wire Y))).pre (x.wire.mul Y (H g)).symm

abbrev link : IsoA (x.wire (Y ⊗ₒ H g)) (x.wire Y ⊗ₒ c.c.B.v g) :=
  (x.wire.mul ..).symm.trans ((tLeft _).iso (c.page g))

theorem slot_π :
    (c.slot Y g).π = (c.link Y g).hom ≫ₐ x.wire Y ◁ₐ c.c.π.app g := by
  change (x.wire.mul ..).inv ≫ₐ x.wire Y ◁ₐ (_ ≫ₐ _) = (_ ≫ₐ _) ≫ₐ _
  rw [wl_seq, Mor.seq_assoc]
  rfl

abbrev floor := (c.slot Y g).map (x.eye v).eval

abbrev lo : (tags x v).pred (H g) := (x.a.port v).sys.pre (c.leg g).π ⊥
abbrev hi : (tags x v).pred (H g) := (x.a.port v).sys.pre (c.leg g).stop ⊥

private theorem lcyl {Z : x.B.N} (f : Mor (x.wire (H g)) Z) :
    ((x.eye v).eval.map ((x.wire.mul Y (H g)).inv ≫ₐ (tLeft (x.wire Y)).map f)).ker =
      (tags x v).ten.lcyl (Y := H g) Y ((x.a.port v).sys.pre f ⊥) := by
  rw [← Mor.pull_bot]
  let P := (x.a.port v).sys
  show P.pre _ ⊥ = (P.pull x.wire).ten.lcyl (Y := H g) Y (P.pre f ⊥)
  rw [P.pull_lcyl, P.ten.lcyl_pre, P.ten.lcyl_bot, P.toPP.map_hom, P.toPP.pre_seq]
  rfl

theorem floor_lo :
    (tagPort x v).tag (c.floor v Y g).lo = (tags x v).ten.lcyl Y (c.lo v g) :=
  lcyl (H := H) v Y g (c.leg g).π

theorem floor_hi :
    (tagPort x v).tag (c.floor v Y g).hi = (tags x v).ten.lcyl Y (c.hi v g) := by
  apply (congrArg (tagPort x v).tag ?_).trans (lcyl (H := H) v Y g (c.leg g).stop)
  rw [Leg.hi, floor, slot, ← Leg.map_stop, Leg.pre_stop, ← Leg.map_stop]
  rfl

theorem chart_has (b) (z) :
    (c.c.chart (x.eye v).eval (x.wire Y) g).has
      (((x.eye v).eval.map (c.link Y g).hom) b) z ↔
      (c.floor v Y g).i z = (c.floor v Y g).π b := by
  rw [Coat.chart_has, ← Mor.seq_apply, ← (x.eye v).eval.map_seq, ← c.slot_π]
  rfl

end Carrier

abbrev gain (u w : Atom K Grade) := w.g - u.g
abbrev bin (H : Grade → K) (u w : Atom K Grade) := w.aux ⊗ₒ H (gain u w)
abbrev Msg (x : Costume E S) (H : Grade → K) (u w : Atom K Grade) :=
  x.Msg u.aux (bin H u w)

namespace Carrier

variable {x : Costume E S} {a : S.Record} {H : Grade → K}
variable (c : Carrier x a H) {u w : Atom K Grade}

abbrev launch (u w) := (c.slot w.aux (gain u w)).map x.B.F

abbrev Hood (f : x.entry a u w) (p : Msg x H u w) :=
  p ≫ₐ (c.launch u w).π = f.arr ≫ₐ (c.launch u w).i

abbrev car (p : Msg x H u w) : Ent c.c.B x.B.A (x.atom u) (x.atom w) :=
  Car.mk (p ≫ₐ x.B.F.map (c.link ..).hom)

theorem hood_rep {f p} :
    c.Hood (u := u) (w := w) f p ↔ c.c.Rep f (c.car p) := by
  change (_ ≫ₐ x.B.F.map (c.slot _ _).π = _) ↔ (_ = (_ ≫ₐ _) ≫ₐ _)
  rw [slot_π, x.B.F.map_seq, ← Mor.seq_assoc]
  exact eq_comm

abbrev echo (f : x.entry a u w) : Msg x H u w :=
  f.arr ≫ₐ x.B.F.map (c.slot _ _).lift

abbrev reply (p : Msg x H u w) : x.entry a u w :=
  Car.mk (p ≫ₐ x.B.F.map (c.slot _ _).down)

abbrev trim (p : Msg x H u w) : Msg x H u w :=
  p ≫ₐ x.B.F.map (c.slot _ _).fix

theorem echo_hood (f : x.entry a u w) : c.Hood f (c.echo f) := by
  change (_ ≫ₐ x.B.F.map _) ≫ₐ x.B.F.map (c.slot _ _).π = _
  rw [Mor.seq_assoc, ← x.B.F.map_seq, Leg.lift_π]
  rfl

theorem trim_hood (p : Msg x H u w) : c.Hood (c.reply p) (c.trim p) := by
  change (_ ≫ₐ x.B.F.map _) ≫ₐ x.B.F.map (c.slot _ _).π = _
  rw [Mor.seq_assoc, ← x.B.F.map_seq, Leg.fix_π, x.B.F.map_seq, ← Mor.seq_assoc]
  rfl

variable (v : x.View)

theorem Hood.seen {f : x.entry a u w} {p} {c : Carrier x a H}
    (h : c.Hood f p) :
    (x.eye v).map p ≫ₐ (c.floor v _ _).π =
      (x.eye v).map f.arr ≫ₐ (c.floor v _ _).i := by
  have hh := congrArg (x.eye v).view.map h
  rw [(x.eye v).view.map_seq, (x.eye v).view.map_seq] at hh
  exact hh

theorem Hood.le {f : x.entry a u w} {p} {c : Carrier x a H}
    (h : c.Hood f p) :
    x.range v p ≤ (c.floor v _ _).hi := by
  rintro _ ⟨b,rfl⟩
  apply (Leg.hi_iff _).mpr
  refine ⟨(x.eye v).map f.arr b, ?_⟩
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  exact congrArg (fun k => k b) (h.seen v).symm

theorem trim_seen {p : Msg x H u w} (h : x.range v p ≤ (c.floor v _ _).hi) :
    (x.eye v).map (c.trim p) = (x.eye v).map p := by
  unfold Bench.Eye.map trim
  rw [(x.eye v).view.map_seq]
  change (x.eye v).map p ≫ₐ (x.eye v).eval.map _ = _
  rw [Leg.fix, (x.eye v).eval.map_sub, (x.eye v).eval.map_aid, (x.eye v).eval.map_seq,
    Leg.map_stop]
  apply Mor.ext; intro b
  have hz : (c.floor v _ _).stop ((x.eye v).map p b) = 0 :=
    Mor.mem_ker.mp (h ⟨b,rfl⟩)
  rw [Mor.seq_apply, Mor.sub_apply, Mor.seq_apply, hz]
  simp
  rfl

end Carrier

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
