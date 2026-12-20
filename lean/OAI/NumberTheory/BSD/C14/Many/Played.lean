module

public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C13.Change.Rule
public import OAI.NumberTheory.BSD.C14.Many.Curtain
public import OAI.NumberTheory.BSD.C14.Many.Soft
public import OAI.NumberTheory.BSD.C14.Register.API
public import OAI.NumberTheory.BSD.C14.Tape.Fixed
public import OAI.NumberTheory.BSD.C14.Tape.Walk
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C04.Slot.Point

/-!
# Playing through frame geometry

Combine geometric estimates and uniform pricing via a larger loom.
-/

@[expose] public noncomputable section
set_option autoImplicit false

/-!
## Portal from a loom slot to the register bank

Embed the core via a generic fiber isomorphism. Always possible on a
fresh site, by using the equal-mass tape (a genuine neutral register).
No integrality is required for the slot identification; the arithmetic
costs are always evaluated back in the original loom.
-/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR Loom
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w} {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p q : pr}

structure Portal (F : Frames w) (X : Loom V p q) (B : Box) where
  S : Sites A
  ok : X.OK
  frame : F.Generic (X.slot B 0).fiber S

variable {X : Loom V p q}

def reg (ok : X.OK) {t : ℝ} (ht : 0 < t) : Register A where
  b := X.tape t
  neutral := ok.tape_neutral t
  pos := by
    rw [ok.tape_rank]
    exact mul_pos ok.pos (lt_max_of_lt_left ht)

lemma portal [SlotAPI] (ok : X.OK) (F : Frames w) (B : Box) (avoid : Sites A) :
    ∃ d : Portal F X B, Disjoint d.S avoid := by
  let e := (Iso.mk _ (ok.walk_bijective B B.m 0)).trans
    (Iso.mk _ ⟨ok.eval_fiber_injective le_rfl, ok.eval_fiber_surjective le_rfl⟩).symm
  let r := reg ok B.m_pos
  obtain ⟨n, hn⟩ := (avoid.finite_toSet.image Addr.index).exists_notMem
  exact ⟨⟨_, ok, (F.slot r n).toGeneric.pre e⟩,
    Finset.disjoint_singleton_left.mpr fun h => hn ⟨_, h, rfl⟩⟩

namespace Portal

variable {B C D : Box} (d : Portal F X B)

def move (t : ℝ) : F.Generic (X.slot B t).fiber d.S :=
  d.frame.pre (Iso.mk _ (d.ok.walk_bijective B 0 t))

lemma send_read (t) (U : X.Core B) :
    (d.move t).send (X.read B t U) = d.frame.send U :=
  d.frame.pre_dmap _ _

def slot (C : Box) := d.frame.send (X.slotCut B 0 C)

lemma slot_here (C) : F.B.Here d.S (d.slot C) :=
  d.frame.send_here _

lemma part (h : C ≤ B) : d.frame.send (X.part h) = d.slot C := by
  rw [slot, X.slotCut_eq h]
  rfl

lemma move_slot (t) (h : C ≤ B) : (d.move t).send (X.slotCut B t C) = d.slot C := by
  rw [← d.part h, ← d.send_read t, d.ok.read_part, X.slotCut_eq h]
  rfl

lemma mono (h : D ≤ C) (k : C ≤ B) : d.slot D ≤ d.slot C := by
  rw [← d.part (h.trans k), ← d.part k]
  exact d.frame.send_mono (d.ok.part_mono k h)

lemma len_slot [SlotAPI] (h : C ≤ B) : len (d.slot C) = C.m / B.m := by
  rw [slot, d.frame.len_send, d.ok.len_slotCut h]
  change (X.slot B 0).rank⁻¹ * _ = _
  rw [d.ok.slot_rank, ← div_eq_inv_mul, mul_div_mul_left _ _ d.ok.pos.ne']

end Portal
end OAI.NumberTheory.BSD.C14.Many

/-!
## Closure of fixed footprints

A footprint is a framed fixed cut of the loom. Closed under arbitrary
intersections and sums, and intersecting with a subband distributes over
all sums here.
-/

namespace OAI.NumberTheory.BSD.C14.Many.Portal
open ShaFiniteness Stage Obj HeckeWeil.AR Loom
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w} {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p q : pr} {X : Loom V p q} {B C : Box} (d : Portal F X B)

def Foot (x : F.B.L) : Prop := ∃ U, X.Fixed U ∧ d.frame.send U = x

lemma foot {U : X.Core B} (h : X.Fixed U) : d.Foot (d.frame.send U) := ⟨_, h, rfl⟩

variable [SlotAPI]

lemma foot_slot (h : C ≤ B) : d.Foot (d.slot C) := by
  rw [← d.part h]
  exact d.foot (d.ok.fixed_part h)

namespace Foot
variable {d} {ι : Sort*} {f : ι → F.B.L}

lemma inf {x y} (hx : d.Foot x) (hy : d.Foot y) : d.Foot (x ⊓ y) := by
  obtain ⟨_, hx, rfl⟩ := hx
  obtain ⟨_, hy, rfl⟩ := hy
  exact ⟨_, hx.inf d.ok hy, d.frame.send_inf ..⟩

lemma iInf (h : ∀ i, d.Foot (f i)) : d.Foot (⨅ i, f i) := by
  choose u hu h using h
  exact ⟨_, Fixed.iInf d.ok hu, (d.frame.send_iInf u).trans (iInf_congr h)⟩

lemma iSup (h : ∀ i, d.Foot (f i)) : d.Foot (⨆ i, f i) := by
  choose u hu h using h
  exact ⟨_, Fixed.iSup d.ok hu, (d.frame.send_iSup u).trans (iSup_congr h)⟩

lemma inf_slot (h : ∀ i, d.Foot (f i)) (e : Divide.Sub C B) :
    (⨆ i, f i) ⊓ d.slot C = ⨆ i, f i ⊓ d.slot C := by
  choose u hu h using h
  simp_rw [← h, ← d.frame.send_iSup, ← d.part e.le, ← d.frame.send_inf]
  rw [Fixed.inf_part_iSup d.ok hu e, d.frame.send_iSup]

end Foot
end OAI.NumberTheory.BSD.C14.Many.Portal

/-!
## Reel

One witness for one ready offer; a vertical frame, fresh relative
to all sites used by the controller and words. We frame the placement
geometry here; in particular the vertical and horizontal data have
exactly the footprints in the register bank that are needed for the
many-word cone geometry. We set up a board conditional on a splitting
condition (done subsequently by loom fixed cut calculus).
-/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR C13 C07 Loom Frames
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}

/-- Rank transport by a generic frame. -/
def transfer {Y : A.G.Obj} {S : Sites A} (f : F.Generic Y S) : RankRel Y.DCut F.B.L where
  scale := Y.vol⁻¹
  scale_nonneg := (inv_pos.mpr f.pos).le
  rel x y := f.send x = y
  bot := f.send_bot
  top := f.send_top
  inf := by rintro _ _ _ _ rfl rfl; exact f.send_inf ..
  sup := by rintro _ _ _ _ rfl rfl; exact f.send_sup ..
  len := by rintro _ _ rfl; exact f.len_send _
  closed := isClosed_eq (f.continuous_send.comp continuous_fst) continuous_snd

variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p q : pr} {u : Param}
  {a : Stand F.B u} {c : Counter a} {N : ℕ+} {k : Curtain V p q c N}
  {r : Round a} {o : Offer r}

structure Reel (k : Curtain V p q c N) (o : Offer r)
    extends Portal F k.loom o.b.box where
  fresh : Disjoint S r.sites
  ready : o.b.Ready r.D N
  e : ℝ
  witness : k.Witness o e

lemma reel [SlotAPI] (k : Curtain V p q c N) (h : o.b.Ready r.D N) (avoid : Sites A) :
    ∃ d : Reel k o, Disjoint d.S avoid := by
  obtain ⟨x, dx⟩ := portal k.ok F o.b.box (r.sites ∪ avoid)
  obtain ⟨dx, ex⟩ := Finset.disjoint_union_right.mp dx
  obtain ⟨e, he⟩ := k.exists_witness o h
  exact ⟨⟨x, dx, h, e, he⟩, ex⟩

namespace Reel

variable (d : Reel k o)

def massFrame := d.move o.b.box.m

lemma freshZ : Disjoint d.S a.Z := d.fresh.mono_right Finset.subset_union_left

lemma freshBook : Disjoint (d.S ∪ a.Z) r.paper :=
  Finset.disjoint_union_left.mpr ⟨d.fresh.mono_right r.paper_sub, r.clean⟩

/-- Frame for paired slot at mass. -/
def joint : F.Generic (k.arena.obj o.b.box o.b.box.m).fiber (d.S ∪ a.Z) :=
  d.massFrame.tens c.frame.toGeneric d.freshZ

/-- Frame for paired slot with spectators, having cheap tested cone. -/
def market : F.Generic (k.market o).fiber (d.S ∪ a.Z ∪ r.paper) :=
  d.joint.tens r.bookFrame.toGeneric d.freshBook

def v (i g l) := d.frame.send (k.P.pkt o.b.box 0 i g l)

set_option backward.isDefEq.respectTransparency false in
lemma mass_v (i g l) : d.massFrame.send (k.P.pkt o.b.box o.b.box.m i g l) = d.v i g l := by
  rw [v, ← d.send_read o.b.box.m, k.ok.read_pkt (k.warp.law.one i)]
  rfl

def panel (i : Fin u.d) : Panel F.B.L Dyad :=
  (transfer d.frame).panel (k.warp.law.panel o.b.box 0 i) (d.v i) (fun _ _ => rfl)

lemma width (i) : (d.panel i).width = (bins u N).W := rfl

lemma comm : Pairwise fun i j => (d.panel i).Comm (d.panel j) := by
  intro i j hij
  exact (transfer d.frame).comm (Q := k.warp.law.panel o.b.box 0 j)
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (k.warp.law.pairwise _ _ hij)

lemma stable (C i) : (d.panel i).Stable (d.slot C) :=
  (transfer d.frame).stable rfl (fun _ _ => rfl) rfl (k.warp.law.stable_slotCut _ _ i C)

def cell (i) := d.frame.send (k.sector.cell o.b.box i)

lemma cell_eq : d.cell = (bins u N).cell (tags u) d.v := by
  funext i
  exact (transfer d.frame).iInf (fun _ => (transfer d.frame).inf rfl rfl)

lemma joint_slot (C) (h : C ≤ o.b.box) :
    d.joint.send (k.arena.slot o.b.box o.b.box.m C) = d.slot C :=
  (d.massFrame.tens_send_left c.frame.toGeneric d.freshZ _).trans (d.move_slot _ h)

lemma joint_v (i g l) :
    d.joint.send (k.arena.v o.b.box o.b.box.m i g l) = d.v i g l :=
  (d.massFrame.tens_send_left c.frame.toGeneric d.freshZ _).trans (d.mass_v i g l)

lemma joint_h (i g l) :
    d.joint.send (k.arena.h o.b.box o.b.box.m i g l) = c.pktBank i g l :=
  d.massFrame.tens_send_right c.frame.toGeneric d.freshZ _

/-- Framed cones. -/
def cone (j) :=
  coneCut o.b.box d.slot (fun i g x y =>
    d.v i g x ⊓ c.pktBank i (g + label u j i) y) o.b.slope d.e

lemma joint_cone (j) :
    d.joint.send (k.arena.cone o.b.box o.b.box.m (label u j) o.b.slope d.e) = d.cone j :=
  (transfer d.joint).coneCut d.joint_slot fun _ _ _ _ =>
    (transfer d.joint).inf (d.joint_v _ _ _) (d.joint_h _ _ _)

lemma rules (j) : ConeRules o.b.box d.slot d.v
    (fun i g => c.pktBank i (g + label u j i))
    (fun _ => (bins u N).W) (fun _ => u.wid) o.b.slope d.e (d.cone j) :=
  (transfer d.joint).coneRules d.joint_slot d.joint_v (fun _ _ _ => d.joint_h _ _ _)
    (d.joint_cone j) (d.witness.rules j)

lemma here (j) : F.B.Here (d.S ∪ a.Z) (d.cone j) := by
  rw [← d.joint_cone]; exact d.joint.send_here _

/-- The framed cone with tests. -/
def cut := feather o.move d.cone

lemma market_cut : d.market.send (k.tested o d.e) = d.cut := by
  rw [Curtain.tested, Arena.tested, testedJoin, Generic.send_iSup]
  refine iSup_congr fun j => (d.joint.tens_send r.bookFrame.toGeneric d.freshBook _ _).trans ?_
  rw [o.send_shot, d.joint_cone]

def Splits : Prop :=
  ∀ (C : Box), C ≤ o.b.box → C.h = o.b.box.h →
    d.slot C ⊓ d.cut ≤ ⨆ j, d.cone j ⊓ d.slot C ⊓ o.move.echo j

variable [SlotAPI]

def board (h : d.Splits) : Board (d.ready.schedule d.witness.lo) (tags u) o.move where
  S := d.S
  apart_work := d.fresh.mono_right o.work
  slot := d.slot
  slot_here := d.slot_here
  mono := d.mono
  len_slot := d.len_slot
  p := d.panel
  width := d.width
  comm := d.comm
  stable _ := d.stable _
  pkt_here _ _ _ := d.frame.send_here _
  q := c.pktBank
  q_here _ _ _ := c.frame.send_here _
  tag_add := tags_add
  move_add := o.move_add
  block_le := c.block_le
  transfer := c.uniform o
  C := d.cone
  cone_here := d.here
  rules := d.rules
  split _ hJ := h _ ((d.ready.schedule d.witness.lo).full_le hJ) rfl

theorem tally_of_splits (h : d.Splits) {Λ base paint : F.B.X}
    (trio : o.Trio N d.S d.slot d.cell Λ base paint) :
    o.Tally d.slot Λ paint d.cut := by
  rw [d.cell_eq] at trio
  exact o.tally d.ready d.witness.lo (d.board h) (c.fraction o 0 _ d.witness.hi) trio

end Reel
end OAI.NumberTheory.BSD.C14.Many

/-!
## Playing a reel through larger slots

Price on a larger loom for the framed cone. Here we isolate exactly
what is needed of the larger slot frames to play the geometry and price:
the slots have the same footprint, frame footprints extend those
from the vertical and horizontal, and we have an integral identification
at mass width.
-/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR C13 C07 Loom Frames Portal
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p q : pr} {u : Param}
  {a : Stand F.B u} {c : Counter a} {N : ℕ+} {k : Curtain V p q c N}
  {r : Round a} {o : Offer r} {Y : Loom V p q}

lemma Curtain.sector_ok [SlotAPI] [A.TorsionComplete] (k : Curtain V p q c N) :
    k.sector.OK :=
  k.warp.sector_ok (tags u) k.vertical k.motion u.P_pos.le

namespace Reel

/-- Frame hypotheses for playing through larger slots. -/
structure Plays (d : Reel k o) (y : Portal F Y o.b.box) : Prop where
  slot {C : Box} (h : C ≤ o.b.box) : y.slot C = d.slot C
  vertical {x} : d.Foot x → y.Foot x
  desktop {x} : F.B.Here r.sites x → y.Foot x
  price : ∃ e : k.market o ≅ᵦ Y.slot o.b.box o.b.box.m, ∀ x,
    (y.move o.b.box.m).send (e.fiber.hom.dcomap x) = d.market.send x

namespace Plays
variable [SlotAPI] {d : Reel k o} {y : Portal F Y o.b.box} (h : d.Plays y)
include h

lemma v (i g l) : y.Foot (d.v i g l) :=
  h.vertical (d.foot (k.ok.split_pkt (k.warp.law.one i) _ g l).toFixed)

lemma cone (j) : y.Foot (d.cone j) := by
  refine Foot.iSup (fun z => (h.vertical (d.foot_slot z.sub)).inf (Foot.iInf fun i =>
    (h.v ..).inf (h.desktop ?_)))
  exact (c.frame.send_here _).mono Finset.subset_union_left

lemma term (j) : y.Foot (d.cone j ⊓ o.move.echo j) :=
  (h.cone j).inf (h.desktop ((o.move.echo_here j).mono (o.desk.trans r.paper_sub)))

lemma cut : y.Foot d.cut := Foot.iSup h.term

lemma splits : d.Splits := by
  intro C hC eq
  rw [inf_comm, ← h.slot hC, Reel.cut, feather, Foot.inf_slot h.term ⟨hC, eq⟩]
  exact iSup_mono fun j => le_of_eq (inf_right_comm ..)

lemma paid :
    ∃ W : Y.Core o.b.box, Y.Split W ∧ y.frame.send W = d.cut ∧
      Y.fee _ o.b.box.m W ≤ Y.rho * o.b.box.m * u.X ^ 2 := by
  obtain ⟨W, hW, hcut⟩ := h.cut
  obtain ⟨e, he⟩ := h.price
  have moved : Y.read _ o.b.box.m W = e.fiber.hom.dcomap (k.tested o d.e) := by
    apply (y.move o.b.box.m).send_injective
    rw [he, d.market_cut, y.send_read, hcut]
  refine ⟨W, hW.split_of_dgood ((y.ok.dgood_read_iff W o.b.box.m).mp ?_), hcut, ?_⟩
  · rw [moved]; exact d.witness.dgood.dcomap e.hom
  · rw [fee, moved, AC.Bundle.fee, ← e.mass_eq, Hom.ofDual_dcomap, e.price_map,
      ← y.ok.slot_rank _ o.b.box.m, ← e.rank_eq]
    exact d.witness.fee

end Plays
end Reel
end OAI.NumberTheory.BSD.C14.Many
