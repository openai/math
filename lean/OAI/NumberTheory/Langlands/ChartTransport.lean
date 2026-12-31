module

public import OAI.NumberTheory.Langlands.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.MeterBasic
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Chart transport

Validity under transport, and firmness under specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open TFun

variable {K N P : Ac.{0}} [Tensor K] [Tensor N] [Tensor P]
variable {F : TFun N P} {G : TFun K N} {H : TFun K P}
variable (η : (G.seq F).TIso H)

namespace TFun.TIso

/-- Wires on ambient objects. -/
def over (X : K) : Mor (F (G X)) (H X) := (η.app X).hom

theorem over_iso (X) : (η.over X).IsIso := IsoA.hom_isIso _

theorem over_nat {X Y : K} (f : Mor X Y) :
    F.Matches (η.over X) (η.over Y) (G.map f) (H.map f) :=
  η.natural f

theorem over_unit :
    F.Matches F.unit.inv (η.over (tUnit K)) G.unit.hom H.unit.hom := by
  apply F.unit.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, IsoA.hom_inv_seq]
  exact η.unit

theorem over_mul (X Y) :
    F.Matches (F.pairWire (η.over X) (η.over Y)) (η.over (X ⊗ₒ Y))
      (G.mul X Y).hom (H.mul X Y).hom := by
  apply (F.mul ..).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, pairWire, Mor.seq_assoc (IsoA.inv _), IsoA.hom_inv_seq]
  exact η.mul X Y

theorem over_bip (X Y) :
    F.Matches (η.over (bip X Y)) (F.bipWire (η.over X) (η.over Y))
      (G.bipIso ..).hom (H.bipIso ..).hom := by
  apply Matches.bip_in
  · simpa using η.over_nat (bip.fst (X := X) (Y := Y))
  · simpa using η.over_nat (bip.snd (X := X) (Y := Y))

theorem over_bipro {ι : Type} [Finite ι] (X : ι → K) :
    F.Matches (η.over (bipro X)) (F.sumWire fun i => η.over (X i))
      (G.biproIso ..).hom (H.biproIso ..).hom := by
  apply Matches.sum_in
  intro i
  simpa using η.over_nat (bipro.proj X i)

theorem over_book {α : Type} (b : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Book K α) :
    (b.map G).Sends (b.map H) F (fun A => η.over (b.v A)) where
  iso _ := η.over_iso _
  unit := η.over_unit.seq (η.over_nat _)
  mul _ _ _ := (η.over_mul ..).seq (η.over_nat _)

end TFun.TIso

namespace LatticeModifications.Dust

namespace Slice

variable {X : N} {Y : P}

structure Sends (p : Mor (F X) Y) (s : Slice X) (t : Slice Y)
    (q : Mor (F s.v) t.v) : Prop where
  iso : q.IsIso
  down : F.Matches p q s.down t.down
  up : F.Matches q p s.up t.up

namespace Sends

variable {p : Mor (F X) Y} {s : Slice X} {t : Slice Y} {q : Mor (F s.v) t.v}

theorem proj (h : Sends p s t q) : F.Matches p p s.proj t.proj :=
  h.down.seq h.up

theorem split (h : Sends p s t q) : F.Tracks s.Split t.Split :=
  (h.up.seq h.down).eqn (Matches.id ..) h.iso h.iso

theorem wr {X' Y'} {r : Mor (F X') Y'} (h : Sends p s t q) (i : r.IsIso) :
    Sends (F.pairWire p r) (s.wr X') (t.wr Y') (F.pairWire q r) :=
  ⟨pairIso h.iso i, h.down.wr _, h.up.wr _⟩

theorem move {X' Y'} {r : Mor (F X') Y'} {e : IsoA X X'} {e' : IsoA Y Y'}
    (h : Sends p s t q) (i : F.Matches p r e.hom e'.hom) :
    Sends r (s.move e) (t.move e') q :=
  ⟨h.iso, i.inv.seq h.down, h.up.seq i⟩

theorem bipros {ι : Type} [Finite ι] {X : ι → N} {Y : ι → P}
    {p : ∀ i, Mor (F (X i)) (Y i)} {s : ∀ i, Slice (X i)} {t : ∀ i, Slice (Y i)} {q}
    (h : ∀ i, Sends (p i) (s i) (t i) (q i)) :
    Sends (F.sumWire p) (Slice.bipros s) (Slice.bipros t) (F.sumWire q) :=
  ⟨sumIso fun i => (h i).iso, Matches.sumMap fun i => (h i).down,
    Matches.sumMap fun i => (h i).up⟩

theorem map (s : Slice X) :
    Sends (F := F) (aid _) s (s.map F.toAF) (aid _) :=
  ⟨Mor.IsIso.aid _, Matches.on_map .., Matches.on_map ..⟩

theorem drag {Y : N} (s : Slice X) (e : IsoA X Y) :
    Sends (F := TFun.id N) e.hom s (s.move e) (aid _) :=
  ⟨Mor.IsIso.aid _, (Mor.seq_aid _).trans (e.hom_inv_seq _).symm,
    (Mor.aid_seq _).symm⟩

end Sends
end Slice

namespace Chart

variable {m : Mill K Badge}

structure Transport (g : Chart m G) (h : Chart m H) (η : (G.seq F).TIso H) where
  obj (A) : Mor (F (g.base A).v) (h.base A).v
  signed (c) : Mor (F (g.signed c).v) (h.signed c).v
  page (A) : Slice.Sends (η.over _) (g.base A) (h.base A) (obj A)
  sign (c) : Slice.Sends (η.over _) (g.signed c) (h.signed c) (signed c)

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Quotient OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.quotient_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Splits OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.splits_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Valid OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.valid_iff

namespace Transport

variable {η} {g : Chart m G} {h : Chart m H} (t : g.Transport h η)

def link : g.mill.Link h.mill F where
  base := t.obj
  car D := η.over (m.car D)

theorem book : g.book.Sends h.book F t.obj where
  iso A := (t.page A).iso
  unit := (η.over_book m.b).unit.seq (t.page _).down
  mul A B C := ((t.page A).up.tensor (t.page B).up).seq <|
    ((η.over_book m.b).mul ..).seq (t.page C).down

theorem db (A) :
    F.Matches (η.over (bip (m.b.v A) (m.b.v A))) (t.link.double A) (g.db A) (h.db A) := by
  unfold Chart.db
  apply (η.over_bip ..).seq
  apply Matches.bip_in
  · erw [bip.map_fst, bip.map_fst]
    exact (Matches.fst ..).seq (t.page A).down
  · erw [bip.map_snd, bip.map_snd]
    exact (Matches.snd ..).seq (t.page A).down

theorem mill : t.link.Sends where
  base := t.book
  carrier := η.over_book m.r.book
  spin H j := (η.over_nat (m.r.turn H j)).seq <|
    (η.over_mul ..).inv.seq ((t.db j).wr (η.over (m.car H)))

theorem term (A D) : Slice.Sends (η.over _) (g.term A D) (h.term A D) (t.link.term A D) :=
  ((t.page A).wr (η.over_iso (m.car D))).move (η.over_mul ..)

theorem terms {ι : Type} [Finite ι] (D) (A : ι → Badges) :
    Slice.Sends (η.over _) (g.terms D A) (h.terms D A) (t.link.terms D A) :=
  (Slice.Sends.bipros (fun i => t.term (A i) D)).move (η.over_bipro _).inv

theorem col (c : Cell Badge) :
    Slice.Sends (η.over _) (g.col c) (h.col c) (t.link.cellCol c) :=
  t.terms ..

theorem row (c : Cell Badge) :
    Slice.Sends (η.over _) (g.row c) (h.row c) (t.link.row c.A c.G c.G) :=
  t.terms ..

theorem weave : g.weave.Sends h.weave t.link t.signed :=
  ⟨t.mill, fun c => (t.sign c).iso, fun c => (t.sign c).up.seq (t.col c).down,
    fun c => (t.col c).up.seq (t.sign c).down⟩

include t in
theorem quotient (B) : F.Tracks (g.Quotient B) (h.Quotient B) := by
  rw [quotient_iff, quotient_iff]
  refine Tracks.and (.all fun A => .all fun _ => (t.page A).split)
    (.and ((t.page ∅).down.invbl (η.over_iso _) (t.page ∅).iso) ?_)
  repeat' apply Tracks.all; intro
  rename_i A D E cat sub
  exact (((η.over_book m.b).mul A D E).seq (t.page E).down).eqn
    (((t.page A).down.tensor (t.page D).down).seq (t.book.mul A D E))
    (pairIso (η.over_iso _) (η.over_iso _)) (t.page E).iso

include t in
theorem splits (c) : F.Tracks (g.Splits c) (h.Splits c) := by
  rw [splits_iff, splits_iff]
  exact Tracks.and
    (((t.sign c).up.seq ((t.col c).proj.seq (t.sign c).down)).eqn
      (Matches.id ..) (t.sign c).iso (t.sign c).iso)
    (((t.sign c).up.seq ((η.over_nat (m.cell c).d).seq (t.row c).down)).eqn
      (Matches.zero ..) (t.sign c).iso (t.row c).iso)

include t in
theorem valid (B) : F.Tracks (g.Valid B) (h.Valid B) := by
  rw [valid_iff, valid_iff]
  exact Tracks.and (t.quotient B) (.and (t.book.separates B)
    (.and (.all fun c => .all fun _ => t.splits c)
      (.and (t.weave.valid B) (t.weave.separates B))))

def map (g : Chart m G) (F : TFun N P) :
    g.Transport (g.map F) (TI.refl (G.seq F)) where
  obj _ := aid _
  signed _ := aid _
  page _ := Slice.Sends.map _
  sign _ := Slice.Sends.map _

def drag (g : Chart m G) {H : TFun K N} (e : G.TIso H) :
    g.Transport (g.drag e) ((TIso.seqId G).trans e) where
  obj _ := aid _
  signed _ := aid _
  page A := by
    have p := Slice.Sends.drag (g.base A) (e.app _)
    dsimp [TIso.over, TIso.seqId]
    erw [Mor.aid_seq]
    exact p
  sign c := by
    have p := Slice.Sends.drag (g.signed c) (e.app _)
    dsimp [TIso.over, TIso.seqId]
    erw [Mor.aid_seq]
    exact p

end Transport
end Chart

open Supply

structure Discount (F : TFun N P) (p : Cost N) (q : Cost P) : Prop where
  meter : q.Meter
  rank (X) : q.rank (F X) = p.rank X
  cost {X Y : N} (f : Mor X Y) : q.cost (F.map f) ≤ p.cost f

namespace Discount

variable {p : Cost N} {q : Cost P} (d : Discount F p q)
variable {X Y : N} {X' Y' : P}
include d

theorem value {x : Mor (F X) X'} (a : x.IsIso) : q.rank X' = p.rank X :=
  (d.meter.rank_iso a.iso).symm.trans (d.rank _)

theorem loss {x : Mor (F X) X'} {y : Mor (F Y) Y'}
    (a : x.IsIso) (b : y.IsIso) {f f'} (h : F.Matches x y f f') :
    p.loss f ≤ q.loss f' :=
  sub_le_sub (d.value a).ge ((d.meter.cost_square a b h.eq).ge.trans (d.cost _))

theorem firm {α : Type} [DecidableEq α] {v : Weave N α} {w : Weave P α}
    {x : v.toMill.Link w.toMill F} {y} (s : v.Sends w x y) {B}
    (h : v.Firm B p) : w.Firm B q := by
  intro A G j jg fits apart
  rw [d.value (s.iso _), d.value (s.iso _)]
  refine (h A G j jg fits apart).trans (sub_le_sub ?_ (d.value (s.mill.col ..)).le)
  exact d.loss (bipIsoWire (s.mill.col ..) (s.mill.row ..)) (s.mill.row ..)
    (x.stack (fun _ _ _ => s.mill.emit ..) (fun _ _ => s.mill.emit ..))

end Discount

namespace Chart
variable {m : Mill K Badge} {g : Chart m G} {B : Badges}

theorem Valid.map (v : g.Valid B) (F : TFun N P) : (g.map F).Valid B :=
  ((Transport.map g F).valid B).send v

theorem Valid.drag (v : g.Valid B) {H : TFun K N} (e : G.TIso H) : (g.drag e).Valid B :=
  ((Transport.drag g e).valid B).send v

theorem Valid.reflects (d : F.Detects) (v : (g.map F).Valid B) : g.Valid B :=
  ((Transport.map g F).valid B).pull d v

theorem map_firm (F : TFun N P) {p : Cost N} {q : Cost P} (d : Discount F p q)
    (h : g.weave.Firm B p) : (g.map F).weave.Firm B q :=
  d.firm (Transport.map g F).weave h

theorem drag_firm {H : TFun K N} (e : G.TIso H) {p : Cost N}
    (hp : p.Meter) (h : g.weave.Firm B p) : (g.drag e).weave.Firm B p :=
  Discount.firm ⟨hp, fun _ => rfl, fun _ => le_rfl⟩ (Transport.drag g e).weave h

end Chart
end LatticeModifications.Dust
end OAI.NumberTheory.Langlands

