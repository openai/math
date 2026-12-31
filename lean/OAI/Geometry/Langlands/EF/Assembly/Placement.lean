module

import OAI.Geometry.Langlands.EF.Assembly.Route
public import OAI.Geometry.Langlands.EF.Assembly.Manifest

import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# Packing certificate, finishing manifest placement
-/

noncomputable section

/-! Packing requests and drop commands for a manifest. -/

namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

/-- Read a table by tag. -/
def fetch {ι A : Type} (k : ι → ℕ) (v : ι → A) (d : A) : ℕ → A :=
  Function.extend k v (fun _ => d)

section
variable {ι A : Type} {k : ι → ℕ}

lemma fetch_hit (inj : Function.Injective k) (v : ι → A) (d : A) (i) :
    fetch k v d (k i) = v i :=
  inj.extend_apply _ _ _

lemma fetch_miss (v : ι → A) (d : A) (x) (h : ∀ i, k i ≠ x) :
    fetch k v d x = d := by
  simp [fetch, Function.extend, h]

lemma fetch_spec (inj : Function.Injective k) (v : ι → A) (d : A) (x) :
    ((∀ i, k i ≠ x) ∧ d = fetch k v d x) ∨
    (∃ i, (∀ t, k t = x ↔ t = i) ∧ v i = fetch k v d x) := by
  by_cases h : ∃ i, k i = x
  · obtain ⟨i,rfl⟩ := h
    exact .inr ⟨i,fun _ => inj.eq_iff, (fetch_hit inj v d i).symm⟩
  · exact .inl ⟨not_exists.mp h, (fetch_miss v d x (not_exists.mp h)).symm⟩

end

def dark (s : Scale) : FullAsk s :=
  (false,(0,fun _ => (false,0,fun _ => 0)),fun _ => 0)

def shorten (j : Fin (classes s)) (a : FullAsk s) : Ask s j :=
  (a.1,a.2.1,fun i => a.2.2 (i.castLE (size_le_max j)))

private lemma dark_valid (j : Fin (classes s)) : (shorten j (dark s)).Valid := by
  simp [Ask.Valid, Ask.spec, shorten, dark, Meta.total, Meta.mode, used]

def shortenAll (src : Shelf s → FullAsk s) : Workers s → Requests s :=
  fun a i => shorten i.1 (src (a,i))

variable (l : Buckets s m p) (w : Weather s l.bins g)

namespace Package

variable (u : Manifest s l.bins)

def address (x : Ticket s) : ℕ :=
  fetch rowTag (fun j => (l.addr j).val) (G s) (u.rowMark x)

def full (v : Node s) : FullAsk s :=
  (true, u.header v, fun i => BitVec.ofNat _ (address l u (v,i)))

def record (x : Shelf s) : FullAsk s :=
  fetch u.storeMark (full l u) (dark s) (w.shelfTag x)

def source (x : Drop s l.bins) : ℕ :=
  fetch u.wireMark u.col 0 (w.dropTag x)

def pack : Packing s l.bins :=
  (shortenAll (record l w u), fun x => BitVec.ofNat _ (source l w u x))

variable {u} (h : u.Valid)

private lemma ask_on (v : Node s) :
    (pack l w u).ask (h.place w v) = shorten _ (full l u v) := by
  change shorten _ (record l w u (h.place w v)) = _
  rw [record, ← (h.place_iff w v _).mpr rfl, fetch_hit u.storeMark_inj]

private lemma ask_off (x : Shelf s) (e : x ∉ Set.range (h.place w)) :
    (pack l w u).ask x = shorten _ (dark s) := by
  change shorten _ (record ..) = _
  rw [record, fetch_miss _ _ _ (fun v eq => e ⟨v,(h.place_iff w _ _).mp eq⟩)]

private lemma file_at (f : Requests s → Prog s) (t : Coord s m p → Chunk s)
    (a : Workers s) (j : RowId s l.bins) :
    l.file ((pack l w u).commands f) t a (l.addr j) =
      gather (fun i => t (l.map (j.1,i))) (BitVec.ofNat _ (source l w u (a,j))) := by
  rw [Buckets.file, l.addr.injective.extend_apply]; rfl

include h in
private lemma read_none (v : Node s) (k : ℕ) (e : u.demand v ≤ k) :
    u.read v k = none := by
  rw [Manifest.read]; split
  · apply Option.not_isSome_iff_eq_none.mp
    rw [h.active]
    exact fun h => (Nat.not_lt.mpr e) (of_decide_eq_true h)
  · rfl

private lemma gsmall (s : Scale) : G s < 2^s.h :=
  Nat.div_lt_self (Nat.two_pow_pos _) (by decide)

private lemma address_none (x : Ticket s) (hx : u.ticket x = none) :
    address l u x = G s := by
  apply fetch_miss
  intro i e
  have a : i.1.val = u.bin x := (Nat.pair_eq_pair.mp e).1
  rw [Manifest.bin,hx] at a
  exact i.1.isLt.ne a

private lemma buffer_cell (f : Requests s → Prog s) (t : Coord s m p → Chunk s) (x : Ticket s) :
    (let i := (BitVec.ofNat s.h (address l u x)).toNat
     if hi : i < G s then
       l.file ((pack l w u).commands f) t (h.place w x.1).1 ⟨i,hi⟩
     else fun _ => false) =
      ((u.ticket x).map (t ∘ l.map)).getD (fun _ => false) := by
  dsimp only
  cases e : u.ticket x with
  | none =>
    simp [address_none l x e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (gsmall s)]
  | some c =>
    have bin : u.bin x = c.1.val := by rw [Manifest.bin,e]
    obtain ⟨j,row,b,drop⟩ := h.drop_eq w x (by rw [bin]; exact c.1.isLt)
    have addr : address l u x = (l.addr j).val := by
      rw [address, ← row, fetch_hit rowTag_inj]
    have src : source l w u ((h.place w x.1).1,j) = c.2.val := by
      rw [source, ← drop, fetch_hit u.wireMark_inj, Manifest.col,e]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((l.addr j).isLt.trans (gsmall s)),
      dite_eq_left (l.addr j).isLt, Fin.eta]
    rw [file_at, src, gather, Fin.ext (b.trans bin)]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (c.2.isLt.trans_le w.src_fit)]

lemma match_pack : Match l u (pack l w u) (h.place w) where
  valid i := by
    by_cases a : i ∈ Set.range (h.place w)
    · obtain ⟨v,rfl⟩ := a
      rw [ask_on]
      exact ⟨(h.total v).trans (h.enough v), h.modes v⟩
    · rw [ask_off l w h _ a]; exact dark_valid _
  on i := by
    constructor
    · contrapose!
      intro a
      rw [ask_off l w h _ a]; exact Bool.false_ne_true
    · rintro ⟨v,rfl⟩
      rw [ask_on]; rfl
  header v := by rw [ask_on]; rfl
  buffer f t v k := by
    rw [ask_on, Ask.buffer]
    split
    · rename_i e
      have m := e.trans_le (size_le_max _)
      rw [Manifest.read, dite_eq_left m]
      exact buffer_cell l w h f t (v,⟨k,m⟩)
    · rename_i e
      rw [read_none l h v k ((h.enough v).trans (Nat.le_of_not_gt e))]
      rfl

end Package
end OAI.Geometry.Langlands.EF.Assembly

/-! Proof of placement with trivalent cost bound. -/

namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

open TCGrid Package

variable {γ X : Type} [Bits X] {enc : γ → X} {u : γ → Manifest s B}

namespace Weather

variable (w : Weather s B g)

private def arena (w : Weather s B g) : Balance.Arena g (Ticket s) (Page.pages s) where
  rank := Prod.fst
  M := s.T^5
  events := w.tickets
  size := w.pages
  bound_cap := w.cap_fit
  bound_M := w.mag

private lemma shelf_col :
    g.Col enc 120 (fun _ => w.shelfTag) := by
  have a := g.col_const enc (fun i => (w.roster i.1).val) w.shelves
    (fun _ => lt_trans (Fin.isLt _) w.t_fit)
  have b := g.col_const enc (fun i => i.2.1.val) w.shelves
    (fun _ => lt_trans (Fin.isLt _) w.classes_fit)
  have c := g.col_const enc (fun i => i.2.2.val) w.shelves
    (fun i => i.2.2.isLt.trans (lt_of_le_of_lt (Nat.div_le_self ..) w.count_fit))
  exact (a.pair b).pair c

private lemma drop_col :
    g.Col enc 120 (fun _ => w.dropTag) :=
  ((g.col_const enc (fun i : Drop s B => i.2.1.val) w.drops
      (fun _ => lt_trans (Fin.isLt _) w.bin_fit)).pair
    (g.col_const enc (fun i : Drop s B => (w.roster i.1).val) w.drops
      (fun _ => lt_trans (Fin.isLt _) w.t_fit))).pair
    (g.col_const enc (fun i : Drop s B => i.2.2.val) w.drops
      (fun _ => lt_trans (Fin.isLt _) w.slot_fit))

include w

private lemma row_col :
    g.Col enc 18 (fun _ => rowTag (s := s) (B := B)) :=
  (g.col_const enc (fun i : RowId s B => i.1.val) w.rows
    (fun _ => lt_trans (Fin.isLt _) w.bin_fit)).pair
  (g.col_const enc (fun i : RowId s B => i.2.val) w.rows
    (fun _ => lt_trans (Fin.isLt _) w.slot_fit))

end Weather

namespace Stamped

variable (hu : Stamped g enc u) (w : Weather s B g)
include hu w

private lemma station :
    g.Col enc (60000000000 * g.w) (fun a => (u a).station) :=
  (w.arena.assigns hu.bin _ w.rounds).mono (by have := w.rounds; omega)

private lemma kind :
    g.Col enc 100000003 (fun a => (u a).kind) :=
  hu.demand.tabulate _ (tier s) w.sizes (fun a v => Nat.lt_succ_of_le ((hu.valid a).fits v).2)
    (fun _ _ => lt_trans (tier_bound ..) w.classes_fit)

private lemma store_key :
    g.Col enc (400000000000 * g.w) (fun a => (u a).storeKey) :=
  ((hu.station w).pair (hu.kind w)).mono (by have := g.large; omega)

private lemma wire_key :
    g.Col enc (400000000000 * g.w) (fun a => (u a).wireKey) :=
  (hu.bin.pair ((hu.station w).reindex Prod.fst w.tickets)).mono (by have := g.large; omega)

private lemma store :
    g.Col enc (8000000000000 * g.w) (fun a => (u a).storeMark) :=
  ((hu.store_key w).pair (hu.store_key w).seats).mono (by have := g.large; omega)

private lemma wire :
    g.Col enc (8000000000000 * g.w) (fun a => (u a).wireMark) :=
  ((hu.wire_key w).pair (hu.wire_key w).seats).mono (by have := g.large; omega)

private lemma row :
    g.Col enc (8000000000000 * g.w) (fun a => (u a).rowMark) :=
  (hu.bin.pair (hu.wire_key w).seats).mono (by have := g.large; omega)

end Stamped

variable (l : Buckets s m p) (w : Weather s l.bins g) {u : γ → Manifest s l.bins}
  (hu : Stamped g enc u)
include w hu

private lemma addr :
    g.Col enc (20000000000000 * g.w) (fun a => address l (u a)) := by
  have v := g.col_const enc (fun i => (l.addr i).val) w.rows
    (fun _ => lt_trans (Fin.isLt _) w.file_fit)
  have d := g.col_const enc (fun _ => G s) w.tickets (fun _ => w.file_fit)
  exact ((hu.row w).fetch w.row_col v d (fun _ _ => fetch_spec rowTag_inj ..)).mono
    (by have := g.large; omega)

private lemma src_col :
    g.Col enc (20000000000000 * g.w) (fun a => source l w (u a)) :=
  (w.drop_col.fetch (hu.wire w) hu.col (Col.zero _ _ w.drops)
    (fun a _ => fetch_spec (u a).wireMark_inj ..)).mono (by have := g.large; omega)

-- Some packing types are wide products of indexed bits.
set_option synthInstance.maxSize 512

private lemma ask_list :
    g.Has enc (21000000000000 * g.w) (fun a => full l (u a)) := by
  have z := hu.header.pair ((addr l w hu).toBitVec s.h)
  let f (x : (Node s → Meta s) × (Ticket s → BitVec s.h)) (v) : FullAsk s :=
    (true,x.1 v,fun i => x.2 (v,i))
  have rw : Rewire f := .pi fun v => .pair (.const _) (.pair ((Rewire.eval v).comp .fst)
    (.pi fun i => (Rewire.eval (v,i)).comp .snd))
  exact (z.rewire rw).mono (by have := g.large; omega)

private lemma records :
    g.Has enc (200000000000000 * g.w) (fun a => record l w (u a)) :=
  ((ask_list l w hu).fetch (dark s) w.shelf_col (hu.store w) w.record w.shelf_bits
    (by rw [Nat.card_fin]; exact w.page_bits)
    (fun a _ => fetch_spec (u a).storeMark_inj ..)).mono (by have := g.large; omega)

omit w hu in
private lemma shorter :
    Rewire (shortenAll (s := s)) := by
  have rw (j : Fin (classes s)) : Rewire (shorten j) :=
    .pair .fst (.pair (.comp .fst .snd)
      (.pi fun k => .comp (.eval (k.castLE (size_le_max j))) (.comp .snd .snd)))
  exact .pi fun a => .pi fun i => (rw i.1).comp (.eval (a,i))

private lemma has_pack : g.Has enc (limit g.w) (fun a => pack l w (u a)) :=
  (((records l w hu).rewire shorter).pair ((src_col l w hu).toBitVec (s.n^12))).mono
    (by unfold limit; omega)

omit w hu in
public theorem placement : Placement := by
  intro _ _ _ _ l w _ _ _ _ _ hu
  exact ⟨_, has_pack l w hu, fun a => ⟨_, match_pack l w (hu.valid a)⟩⟩

end OAI.Geometry.Langlands.EF.Assembly
