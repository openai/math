module

import OAI.Geometry.Langlands.EF.TCGrid.Transport
import OAI.Geometry.Langlands.EF.Assembly.Post
public import OAI.Geometry.Langlands.EF.Assembly.Dispatch

import OAI.Geometry.Langlands.EF.DSLClosure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Numerical bus and post columns, dispatch
-/

noncomputable section

/-! Numerical bus allocation and port columns. -/

namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

open Bus

def distribute (r : ℕ) {n : ℕ} (i : Fin n) :=
  r/n + (if i.val < r%n then 1 else 0)

lemma sum_distribute (r : ℕ) {n : ℕ} (hn : 0 < n) : (∑ᶠ i : Fin n, distribute r i) = r := by
  have c : (∑ i : Fin n, if i.val < r%n then 1 else (0:ℕ)) = r%n := by
    rw [← Finset.sum_filter]
    have h : ({i : Fin n | i.val < r%n} : Finset _) =
        Finset.Iio (⟨_,Nat.mod_lt r hn⟩ : Fin n) := by
      ext; simp [Fin.lt_def]
    rw [h]
    simp
  unfold distribute
  rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, c]
  simpa using Nat.div_add_mod r n

def padding (m : ℕ) (d : Desc s) (v : Node s) :=
  distribute (bus s m - total d) v

namespace Horizon

variable (w : Weather s B g) (h : Horizon s m p B g)
variable (a : Pages s m p)

private lemma edge_fee (e : Edge s) :
    length a.val e * s.Q ≤ a.val.len e + overhead s := by
  rw [length]; split
  · simp
  rw [need, Nat.add_mul, one_mul, overhead, ← add_assoc]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

private lemma raw_le (v) : raw a.val p v ≤ ports s * portBound s := by
  have h' (u : Source s p) : amt a.val u ≤ portBound s := by
    cases u with
    | empty => exact Nat.zero_le _
    | pin => exact Nat.le_add_left (packLen s) _
    | tap e =>
      rw [amt, length]; split
      · exact Nat.zero_le _
      apply le_trans _ (Nat.le_add_right _ (packLen s))
      exact Nat.add_le_add_right (Nat.div_le_div_right
        (Nat.add_le_add_right (a.property.small e) _)) 1
  rw [raw, finsum_eq_sum_of_fintype]
  simpa [Port, vols] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h' (a.val.src p v i))

include w h

lemma space : total a.val + pages s * size s 0 ≤ bus s m := by
  apply Nat.le_of_mul_le_mul_right _ w.q_pos
  rw [add_mul]
  apply le_trans _ h.room
  apply Nat.add_le_add_right
  rw [total, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun e _ => edge_fee a e)).trans ?_
  rw [Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype]
  exact Nat.add_le_add a.property.total (by simp [Edge])

def tail (w : Weather s B g) (h : Horizon s m p B g) (a : Pages s m p) :
    Tail a.val (bus s m) where
  pad := padding m a.val
  sum_pad := by
    unfold padding
    rw [sum_distribute _ h.many, Nat.add_sub_of_le]
    exact (Nat.le_add_right ..).trans (h.space w a)

private lemma bounds (v : Node s) :
    size s 0 ≤ Post.amount (tail w h a) p v ∧ Post.amount (tail w h a) p v ≤ maxSize s := by
  let r := bus s m - total a.val
  have lo : size s 0 ≤ r / pages s :=
    (Nat.le_div_iff_mul_le h.many).mpr (by rw [mul_comm]; have := h.space w a; omega)
  have hi : r / pages s ≤ bus s m / pages s := Nat.div_le_div_right (Nat.sub_le ..)
  have := raw_le a v
  have := h.fits
  change size s 0 ≤ raw a.val p v + distribute r v ∧
    raw a.val p v + distribute r v ≤ maxSize s
  unfold distribute
  split <;> omega

omit w in
private lemma fit : Bus.Fits a.val := fun e =>
  (a.property.small e).trans_lt h.width

lemma correct (l : Buckets s m p) :
    (Post.issue (tail w h a) l).Valid ∧ Serves l a.val (Post.issue (tail w h a) l) :=
  ⟨Post.valid _ l (h.fit a) (h.bounds w a) a.property,
    Post.serves _ l (h.fit a) (h.bounds w a)⟩

end Horizon


structure Chart (s : Scale) (m p B : ℕ) (g : TCGrid) : Prop where
  w : Weather s B g
  h : Horizon s m p B g

namespace Chart
open TCGrid Bus Post

variable (c : Chart s m p B g)
include c
local notation "input" => (Subtype.val : Pages s m p → Desc s)

lemma node : Nat.card (Node s) ≤ g.N := (Nat.card_fin _).trans_le c.w.pages
lemma edge : Nat.card (Edge s) ≤ g.N := (Nat.card_fin _).trans_le c.h.edge_card
lemma ports : Nat.card (PortId s) ≤ g.N := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact c.h.edge_card

lemma page_fit : pages s < 2^g.w := lt_of_le_of_lt c.w.pages g.fits
lemma edge_fit : edges s < 2^g.w := lt_of_le_of_lt c.h.edge_card g.fits
omit c in
lemma two (g : TCGrid) : 2 < 2^g.w :=
  lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide)
    ((by decide : 2 ≤ 1000).trans g.large))

lemma len :
    g.Col input 1 (fun a e => a.val.len e) :=
  ((g.has_id input).rewire .snd).toNat c.edge (by simpa using c.h.key_bits)

lemma enum :
    g.Col input 1 (fun _ (e : Edge s) => e.val) :=
  g.col_const _ _ c.edge (fun _ => lt_trans (Fin.isLt _) c.edge_fit)

lemma lengths :
    g.Col input 9 (fun a => length a.val) := by
  have z := TCGrid.Col.zero g input c.edge
  have a := c.len.add (g.col_const _ _ c.edge (fun _ => c.h.header_fit))
  have b := a.div (g.col_const _ _ c.edge (fun _ => c.h.q_fit))
  exact c.len.iteEq z z (b.add (g.ones_col _ c.edge))

lemma start_col :
    g.Col input 12 (fun a => start a.val) :=
  c.enum.sumLT c.enum c.lengths

omit c in
def fields (a : Pages s m p) (i : PortId s) := (a.val.1 i.1).2 i.2

omit c in
private lemma fields_has :
    g.Has input 0 fields :=
  (g.has_id input).rewire (j := fun d (i : PortId s) => (d.1 i.1).2 i.2)
    (.pi fun i => by
      have h : Rewire (fun x : Desc s => x.1 i.1) := (Rewire.eval i.1).comp .fst
      exact (Rewire.eval i.2).comp (.comp .snd h))

lemma index :
    g.Col input 1 (fun a i => (fields a i).2.2.1.toNat) :=
  (fields_has.array (.comp .fst (.comp .snd .snd))).toNat c.ports
    (by simpa using c.h.key_bits)

omit c in
private lemma formula (a : Pages s m p) (i : PortId s) (f : Source s p → ℕ)
    (hz : f .empty = 0) (r : ℕ → ℕ) (pin : ∀ q, f (.pin q) = r q.val) :
    let y := fields a i
    let n := y.2.2.1.toNat
    let tap := fun b => ∑ᶠ e : Edge s, if e.val = n then f (.tap e b) else 0
    (if y.1.toNat = 0 then 0
     else if y.2.1.toNat = 0 then if n < p then r n else 0
     else if y.2.2.2.1.toNat = 0 then tap false else tap true) =
      f (a.val.src p i.1 i.2) := by
  rw [Desc.src]
  unfold fields
  generalize (a.val.1 i.1).2 i.2 = y
  rcases y with ⟨on',edge',n,b,_⟩
  cases on'
  · simp [hz]
  cases edge'
  · by_cases h : n.toNat < p <;> simp [h,pin,hz]
  have e (b) :
      (∑ᶠ e : Edge s, if e.val = n.toNat then f (.tap e b) else 0) =
        f (if h : n.toNat < edges s then .tap ⟨_,h⟩ b else .empty) := by
    split
    · exact finsum_hit _ (fun _ => by rw [Fin.ext_iff])
    · have (i : Edge s) : i.val ≠ n.toNat := by omega
      simp [this,hz]
  cases b <;> simp [e]

private lemma port (f : Pages s m p → Source s p → ℕ)
    (hz : ∀ a, f a .empty = 0)
    (r : ℕ → ℕ) (pin : ∀ a q, f a (.pin q) = r q.val)
    {k j : ℕ}
    (pins : g.Col input k (fun a i => r (fields a i).2.2.1.toNat))
    (taps : ∀ b, g.Col input j (fun a e => f a (.tap e b))) :
    g.Col input (k+2*j+15)
      (fun a (i : PortId s) => f a (a.val.src p i.1 i.2)) := by
  have hs : g.Has input 0 fields := fields_has
  have ha := (hs.array .fst).bool c.ports
  have hb := (hs.array (.comp .fst .snd)).bool c.ports
  have hd := (hs.array (.comp .fst (.comp .snd (.comp .snd .snd)))).bool c.ports
  have z := TCGrid.Col.zero g input c.ports
  have l := c.index.iteLT (g.col_const _ _ c.ports (fun _ => c.h.packet_fit)) pins z
  have t := hd.iteEq z (c.index.sumEq c.enum (taps false)) (c.index.sumEq c.enum (taps true))
  exact ((ha.iteEq z z (hb.iteEq z l t)).mono (by omega)).congr
    (fun a i => formula a i (f a) (hz a) r (pin a))

lemma vol :
    g.Col input 34 (fun a (i : PortId s) => vols a.val p i.1 i.2) :=
  c.port (fun a => amt a.val) (fun _ => rfl) (fun _ => packLen s) (fun _ _ => rfl)
    (g.col_const _ _ c.ports (fun _ => c.h.pack_fit))
    (fun _ => c.lengths)

lemma band_col :
    g.Col input 20 (fun a (i : PortId s) => band (a.val.src p i.1 i.2)) :=
  c.port (fun _ => band) (fun _ => rfl) (fun n => n+2) (fun _ _ => rfl)
    (c.index.add (g.col_const _ _ c.ports (fun _ => two g)))
    (fun b => g.col_const _ (fun _ => b.toNat) c.edge
      (fun _ => lt_trans (by have := b.toNat_le; omega) (two g)))

lemma base_col :
    g.Col input 39 (fun a (i : PortId s) => base a.val (a.val.src p i.1 i.2)) :=
  c.port (fun a => base a.val) (fun _ => rfl) (fun _ => 0) (fun _ _ => rfl)
    (Col.zero _ _ c.ports) (fun _ => c.start_col)

private lemma pins :
    g.Has input 16 (fun a (i : PortId s) => isPacket (a.val.src p i.1 i.2)) :=
  Has.of_bool (c.port (fun _ u => (isPacket u).toNat) (fun _ => rfl)
    (fun _ => 1) (fun _ _ => rfl) (g.ones_col _ c.ports) (fun _ => Col.zero _ _ c.edge))

private lemma spans :
    g.Col input 17 (fun a (i : PortId s) => span a.val (a.val.src p i.1 i.2)) :=
  c.port (fun a => span a.val) (fun _ => rfl) (fun _ => 0) (fun _ _ => rfl)
    (Col.zero _ _ c.ports) (fun _ => c.len)

lemma headers : g.Has input 33 (fun a => ficha a.val p) := by
  have keys : g.Has input 0 (fun a => a.val.key) :=
    (g.has_id input).rewire (j := Desc.key) (.pi fun v => by
      have h : Rewire (fun x : Desc s => x.1 v) := (Rewire.eval v).comp .fst
      exact Rewire.fst.comp h)
  have hs : g.Has input 0 fields := fields_has
  have masks := hs.array (.comp .snd (.comp .snd (.comp .snd .snd)))
  have cols := c.pins.zip ((c.spans.toBitVec (s.n^5)).zip masks)
  have z := keys.zip (cols.rewire (j := fun x v i => x (v,i))
    (.pi fun v => .pi fun i => .eval (v,i)))
  apply z.congr
  intro a
  funext v
  apply Prod.ext rfl
  funext i
  rfl

end Chart
end OAI.Geometry.Langlands.EF.Assembly

/-! Preparing the post numbers and finishing dispatch. -/

namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

open TCGrid

private lemma groupSum {ι κ γ X : Type} [Finite ι] [Finite κ] [Bits X]
    {enc : γ → X} {k : ℕ} {f : γ → (ι × κ) → ℕ}
    (hf : g.Col enc k f) (hi : Nat.card ι ≤ g.N) :
    g.Col enc (k+3) (fun a i => ∑ᶠ j, f a (i,j)) := by
  have h := g.seq_col enc hi
  refine ((h.sumEq (h.reindex Prod.fst hf.card) hf).mono (by omega)).congr ?_
  intro a i
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right, finsum_eq_sum_of_fintype]
  simp [← Fin.ext_iff]

namespace Chart
open TCGrid Bus Post

variable (c : Chart s m p B g)
include c
local notation "input" => (Subtype.val : Pages s m p → Desc s)

private lemma offcol :
    g.Col input 39 (fun a (x : PortId s) => offset a.val p x.1 x.2) := by
  have q := (g.seq_col input c.node).reindex Prod.fst c.ports
  have i := g.col_const input (fun x => x.2.val) c.ports
    (fun _ => lt_trans (Fin.isLt _) c.h.ports_fit)
  apply (q.sumEqLT i q i c.vol).congr
  intro a x
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right, offset, Strip.start,
    finsum_eq_sum_of_fintype]
  simp [← Fin.ext_iff, vols, ite_and]

private lemma rawcol : g.Col input 37 (fun a => raw a.val p) :=
  groupSum c.vol c.node

private lemma numbering : g.Col input 1 (fun _ (v : Node s) => v.val) :=
  g.col_const _ _ c.node (fun _ => lt_trans (Fin.isLt _) c.page_fit)

private lemma totalcol : g.Col input 10 (fun a (_ : Node s) => total a.val) :=
  (Col.sumEq (Col.zero _ _ c.node) (Col.zero _ _ c.edge) c.lengths).congr
    (fun _ _ => finsum_congr fun _ => ite_eq_left rfl)

private lemma pad : g.Col input 40 (fun a => (c.h.tail c.w a).pad) := by
  have r := (g.col_const _ _ c.node (fun _ => c.h.bus_fit)).sub c.totalcol
  have n := g.col_const input _ c.node (fun _ => c.page_fit)
  exact ((r.div n).add (c.numbering.iteLT (r.mod n) (g.ones_col _ c.node)
    (Col.zero _ _ c.node))).mono (by decide)

private lemma begin_col : g.Col input 54 (fun a => (c.h.tail c.w a).begin) :=
  c.totalcol.add (c.numbering.sumLT c.numbering c.pad)

private lemma amount_col :
    g.Col input 78 (fun a => amount (c.h.tail c.w a) p) :=
  c.rawcol.add c.pad

private lemma number_col :
    g.Col input 1 (fun _ (x : Ticket s) => x.2.val) :=
  g.col_const _ _ c.w.tickets (fun x =>
    x.2.isLt.trans (lt_of_le_of_lt ((Nat.le_succ _).trans c.w.sizes) g.fits))

private lemma parts :
    g.Col input 800
      (fun a (x : Ticket s × Port s) => piece a.val p x.1.1 x.1.2 x.2) := by
  let point (x : Ticket s × Port s) := (x.1.1,x.2)
  have wide := c.h.wide
  have k := c.number_col.reindex Prod.fst wide
  have i := c.offcol.reindex point wide
  have addr := (c.base_col.reindex point wide).add (k.sub i)
  have sig := ((c.band_col.reindex point wide).pair addr).add (g.ones_col _ wide)
  have z := Col.zero g input wide
  have j := i.add (c.vol.reindex point wide)
  have r := i.iteLE k (k.iteLT j sig z) z
  refine (r.mono (by decide)).congr ?_
  intro a x
  rw [piece, ite_and]
  rfl

private lemma post :
    g.Col input 2000
      (fun a (x : Ticket s) => code (c.h.tail c.w a) p x.1 x.2) := by
  have t := c.w.tickets
  have k := c.number_col
  have i := c.rawcol.reindex Prod.fst t
  have j := c.amount_col.reindex Prod.fst t
  have z := Col.zero g input t
  have addr := (c.begin_col.reindex Prod.fst t).add (k.sub i)
  have sig := (z.pair addr).add (g.ones_col _ t)
  exact (k.iteLT i (groupSum c.parts t) (k.iteLT j sig z)).mono (by decide)

end Chart

namespace Chart
open Post

variable {l : Buckets s m p}
  (c : Chart s m p l.bins g)
include c
local notation "input" => (Subtype.val : Pages s m p → Desc s)

private lemma static :
    g.Col input 32 (fun _ => cellLabel l) := by
  let base : Coord s m p → ℕ := Sum.elim (fun _ => 2) (fun x => x.1.toNat)
  let pin : Coord s m p → ℕ := Sum.elim (fun x => x.1.val) (fun _ => 0)
  let slot : Coord s m p → ℕ := Sum.elim (fun x => x.2.val) (fun x => x.2.val)
  have b : ∀ x, base x < 2^g.w := by
    rintro (x|x)
    · exact two _
    · exact lt_trans (Nat.lt_succ_of_le x.1.toNat_le) (two g)
  have a : ∀ x, pin x < 2^g.w := by
    rintro (x|x)
    · exact x.1.isLt.trans c.h.packet_fit
    · exact Nat.two_pow_pos _
  have k : ∀ x, slot x < 2^g.w := by
    rintro (x|x)
    · exact x.2.isLt.trans c.h.pack_fit
    · exact x.2.isLt.trans c.h.bus_fit
  have cnt := c.h.cells
  have u := (g.col_const input _ cnt (fun x => a (l.map x))).add
    (g.col_const input _ cnt (fun x => b (l.map x)))
  have v := g.col_const input _ cnt (fun x => k (l.map x))
  apply ((u.pair v).add (g.ones_col _ cnt)).congr
  intro _ x
  unfold cellLabel
  cases l.map x <;> simp [pin,base,slot,label,stamp]

private lemma by_ticket (f : Option (Cell s l.bins) → ℕ) (b : ∀ x, f x < 2^g.w) :
    g.Col input 100000000
      (fun a x => f ((Post.issue (c.h.tail c.w a) l).ticket x)) := by
  refine (c.post.fetch c.static
    (g.col_const _ _ c.h.cells (fun i => b (some i)))
    (g.col_const _ _ c.w.tickets (fun _ => b none)) ?_).mono (by decide)
  intro a x
  dsimp only [Post.issue]
  generalize Post.code _ _ _ _ = n
  cases e : lookup l n with
  | none =>
    exact .inl ⟨(fun _ h => by cases (e.symm.trans ((lookup_spec l).mpr h))), rfl⟩
  | some i =>
    exact .inr ⟨i, fun j => by rw [← lookup_spec, e, Option.some.injEq, eq_comm], rfl⟩

private lemma stamped : Stamped g input (fun a => Post.issue (c.h.tail c.w a) l) where
  valid a := (c.h.correct c.w a l).1
  demand := c.amount_col.mono (by decide)
  header := c.headers.mono (by decide)
  bin := (c.by_ticket (fun x => match x with
    | some i => i.1.val
    | none => l.bins)
    (by rintro (_|i); exact c.w.bin_fit; exact i.1.isLt.trans c.w.bin_fit)).congr (by
      intro a x; unfold Manifest.bin; cases (issue _ l).ticket x <;> rfl)
  col := (c.by_ticket (fun x => match x with
    | some i => i.2.val
    | none => 0)
    (by rintro (_|i); exact Nat.two_pow_pos _; exact i.2.isLt.trans c.h.src_fit)).congr (by
      intro a x; unfold Manifest.col; cases (issue _ l).ticket x <;> rfl)

end Chart

public theorem dispatch : Dispatch := by
  intro s m p g l w h
  exact ⟨_, Chart.stamped ⟨w,h⟩, fun a => (h.correct w a l).2⟩

end OAI.Geometry.Langlands.EF.Assembly
