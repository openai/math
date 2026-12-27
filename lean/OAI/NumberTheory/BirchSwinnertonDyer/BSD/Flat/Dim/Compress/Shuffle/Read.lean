module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Six
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.GridOps

/-!
# Layout readability: common geometry, the port layout, and atlases

Using the DSL in `GridOps`. We work with readable row-address
tables for equivariant grid maps. When indexing palettes (motif
colors, etc.) it is often enough to work separately for each index
and combine at the end with a pi rule.

* Plane tools including recovery of hops.
* Port: all layout fields static except assignment of signed
  incidences and destination grid code; need one old-grid
  permuter for each.
* Atlas: layout codes recovered generically from tables of
  arc assignments and position permutations. Even the move
  field is recovered from those (avoids extra color case splits
  in the actual shrink construction).

For estimates we use explicit moderate tier bounds; the sizes
fixed by a motif or step parameter can be assumed dominated
by the small-scale parameter, without needing to optimize that
dependence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle


open Rows RowAPI Source

variable {q : ℕ} {S : Shape q} {b : Board}
variable {Ω I : Type} {s : Source b Ω} {t u v : ℕ}

/-! ## Generic operations -/

/-- To encode a grid it suffices to recover (for each color)
outputs of the permutation on zero-lane inputs. -/
lemma read_grid (sm : Manageable b S) (g : Ω → Grid S)
    (h : ∀ c, s.Adr (Binary q) t (fun ω (x : S.B) => (g ω).step c (x,0))) :
    s.Got (t+7) (fun ω => gridCode (g ω)) := by
  obtain ⟨_,_,_,_⟩ := id sm
  show s.Adr S.Lane (t+7)
    (fun ω (p : Fin S.d × S.B) => (g ω).step p.1 (p.2,0))
  exact Adr.pi (t := t+6) (fun c => (h c).hi sm)

/-- Recover placed incidences. This uses only the `near` law of a
layout: undo its incidence bijection, then take the appropriate
motif role. -/
lemma read_placed {m : Motif} {f : Frame m S} {g : Ω → Grid S}
    (a : ∀ ω, Layout f (g ω)) (e : Bool)
    (src : Manageable b S) (dst : Manageable b f.dst)
    (so : Nat.card f.O ≤ b.W 16410)
    (sp : Nat.card m.P ≤ b.H) (sd : Nat.card m.D ≤ b.H)
    (hw : s.Got t (fun ω => rows (Binary q) (a ω).which))
    (hl : s.Got u (fun ω => rows (Binary q) ((a ω).rt e).loc)) :
    s.Got (max t u + 50) (fun ω =>
      rows (Binary q) (fun i => ((a ω).rt e).move ((g ω).place i))) := by
  obtain ⟨_,_,_,_⟩ := src
  obtain ⟨_,_,_,_⟩ := dst
  let toRole : f.Dem → f.Role := fun d => (m.dem d.1 false,d.2)
  have hd := (hw.rowsInv (fun ω => (a ω).which_shift)).reps
  have hr := hd.map toRole (fun _ _ => rfl)
  have hm := hr.via hl (fun ω => ((a ω).rt e).loc_shift)
  exact ((hm.cong fun ω _ => ((a ω).near_inv e _).symm).got).up

lemma card_binary {i j : ℕ} (h : i ≤ j) :
    Nat.card (Binary i) ≤ Nat.card (Binary j) := by
  simp only [Nat.card_eq_fintype_card,Binary.card]
  exact Nat.pow_le_pow_right (by decide) h

/-! ## Walks and hops -/

section
variable [Finite I] {g : Ω → Grid S} (h : s.HasGrid t g)
include h

lemma read_walk {c : Ω → I → S.Slot} {x : Ω → I → S.Cell}
    (hc : s.Reg u c) (hx : s.Adr (Binary q) v x)
    (si : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 40)
      (fun ω i => walk (g ω) (c ω i) (x ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have hj := hc.map Prod.snd
  have hh := (h.back hj hx).branch (h.step hj hx) (hc.test Prod.fst)
  refine (hh.cong ?_).up
  intro ω i
  rcases c ω i with ⟨_|_,j⟩ <;> rfl

/-- Evaluating one fixed slot in high-lane address format.
Both neighbor and offset readable. -/
lemma read_slot (c : S.Slot) {x : Ω → I → S.B}
    (hx : s.Reg u x) (si : Nat.card I ≤ b.L := by board_size) :
    s.Adr S.Lane (max t u + 60)
      (fun ω i => walk (g ω) c (x ω i,0)) := by
  have hh := (hx.addrEnd (s.static (fun _ => 0))).lo h.size
  exact ((read_walk h (s.static (fun _ => c)) hh).hi h.size).up

end

lemma read_hop {Tag Z : Type} [AddCommGroup Tag] [AddCommGroup Z] [Finite Z] [Finite I]
    (p : Plane S Tag Z) {g : Ω → Grid S} (h : s.HasGrid t g)
    (sz : Nat.card Z ≤ b.H) (sh : Nat.card (Binary p.t) ≤ b.H)
    {c : Ω → I → S.Slot} {x : Ω → I → p.Site}
    (hc : s.Reg u c) (hx : s.Adr (Binary q) v x)
    (si : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 60)
      (fun ω i => p.hop (g ω) (c ω i) (x ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have hh := read_walk h hc (hx.map (p.cell 0) (p.cell_shift 0))
  refine ((hh.map p.site p.site_shift).cong ?_).up
  intro ω i
  rw [Plane.site_walk,Plane.site_cell]

/-- Standard source key. -/
abbrev publicGrid (b : Board) (S : Shape q) := Source.of b (gridCode (S:=S))

lemma has_grid (sm : Small b S) :
    (publicGrid b S).HasGrid 0 (fun g => g) :=
  ⟨sm.manageable, (publicGrid b S).input⟩

/-! ## Port readability -/

namespace Port.Build
variable {p : Port} (f : p.Build S)

/-- Size facts used for recovering the grid. -/
structure Room (b : Board) : Prop where
  small : Small b S
  point : Nat.card p.Point ≤ b.H
  high : Nat.card (Binary f.plane.t) ≤ b.H
  zero : Nat.card (Binary 0) ≤ b.H
  dst : Manageable b f.dst

lemma room (sm : Small b S) (degree : p.d ≤ b.H) : f.Room b := by
  have sp : Nat.card p.Point ≤ b.H := by
    rw [← Nat.card_congr f.col, Nat.card_fin]
    exact sm.degree
  have sh : Nat.card (Binary f.plane.t) ≤ b.H :=
    (card_binary (le_add_self.trans_eq f.high.symm)).trans sm.high
  have sz : Nat.card (Binary 0) ≤ b.H :=
    (card_binary (Nat.zero_le _)).trans sm.high
  refine ⟨sm,sp,sh,sz,degree,sh,sm.low,?_⟩
  change Nat.card (p.Point × (S.B × Binary 0)) ≤ _
  have := sm.base
  board_size

variable (h : f.Room b)
include h

lemma read_travel :
    (publicGrid b S).Adr (Binary q) 80
      (fun g (x : f.dst.B) => (f.travel g).step (x,0)) := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_,_,_,_,_⟩ := id h
  let s := publicGrid b S
  let u (x : f.dst.B) := f.pt (x,0)
  have hy := s.address (Binary q) (fun x => f.site (x,0))
  have hz := read_hop f.plane (has_grid h.small) h.zero h.high
    (s.static (fun x => f.outgoing (u x))) hy
  have hw := hz.tag (s.static u)
  exact (hw.map (fun z => f.port z.1 z.2) (fun _ _ => rfl)).up

lemma read_gridCode :
    (publicGrid b S).Got 87 (fun g => gridCode (f.grid g)) := by
  refine read_grid (t:=80) h.dst _ (fun c => ?_)
  change (publicGrid b S).Adr (Binary q) 80
    (fun g x => (f.strand g (f.pad.get c)).step (x,0))
  cases f.pad.get c with
  | none => exact f.read_travel h
  | some j =>
      exact ((publicGrid b S).address (Binary q) (fun x => (f.exp j).step (x,0))).up

lemma read_which :
    (publicGrid b S).Got 48 (fun g => rows (Binary q) (f.which g)) := by
  let s := publicGrid b S
  let x (i : Row (Binary q) f.frame.Dem) := f.decode (pair i 0)
  have si : Nat.card (Row (Binary q) f.frame.Dem) ≤ b.L := by
    obtain ⟨⟨_,_,_,_⟩,_,_,_,_⟩ := id h
    change Nat.card (p.Dem × f.plane.SiteRow) ≤ _
    board_size
  exact ((has_grid h.small).inc (s.static (fun i => (x i).1))
    (s.address (Binary q) (fun i => (x i).2))).got

lemma read :
    (publicGrid b S).Got 100 (fun g => layoutCode (f.layout g)) := by
  let s := publicGrid b S
  have hr : s.Got 88 (fun g => routingCode (f.routing g)) :=
    (f.read_gridCode h).pair (s.const
      (rows (Binary q) f.move, rows (Binary q) f.loc,
       rows (Binary q) f.bypass, rows (Binary q) f.bank))
  exact ((f.read_which h).pair (hr.repeatOn Bool)).up

end Port.Build

theorem port_reads (p : Port) :
    ∃ C : ℕ, ∀ (b : Board), C ≤ b.H →
    ∀ {q : ℕ} (S : Shape q), Small b S → Nonempty (Grid S) →
    ∀ f : p.Build S, Reads (b.tier C) gridCode (fun g => layoutCode (f.layout g)) := by
  refine ⟨max p.d 100,?_⟩
  intro b hb q S sm _ f
  exact (f.read (f.room sm ((le_max_left ..).trans hb))).up (le_max_right ..)

/-! ## Atlas readability -/

namespace Six

variable {m : Six} {T : Shape q} {c : ℕ} {g : Ω → Grid S}

/-- Two families of data that suffice to read the atlas. -/
structure Plates (s : Source b Ω) (t : ℕ) (a : ∀ ω, m.Atlas (g ω) T c) : Prop where
  src : Manageable b S
  dst : Manageable b T
  colors : c ≤ b.H
  dem : Nat.card m.Dem ≤ b.H
  point : Nat.card m.Point ≤ b.H
  edge : Nat.card m.Edge ≤ b.H
  arc : ∀ l j, s.Got t (fun ω => rows (Binary q) (fun x => (a ω).arc (l,j,x)))
  img : ∀ e j r, s.Got t (fun ω => rows (Binary q) ((a ω).img e j r))

/-- Assemble an occurrence table by fixing the role/demand/edge
and the color. -/
lemma rows_occ {A X : Type} [Finite A] [Rows (Binary q) X]
    (f : Ω → A × (m.frame S T c).Occ → X)
    (sa : Nat.card A ≤ b.H) (sc : c ≤ b.H)
    (hf : ∀ (d : A) (j : Fin c), s.Adr (Binary q) t
      (fun ω (x : Row (Binary q) T.Cell) => f ω (d,pair (j,x) (0:Binary q)))) :
    s.Got (t+2) (fun ω => rows (Binary q) (f ω)) := by
  show s.Adr (Binary q) (t+2) (fun ω (x : A × Fin c × Row (Binary q) T.Cell) =>
    f ω (x.1,pair x.2 (0:Binary q)))
  exact Adr.pi (t:=t+1) (fun d => Adr.pi (t:=t) (fun j => hf d j))

namespace Plates

variable {a : ∀ ω, m.Atlas (g ω) T c} (h : Plates s t a)
variable (pad : Padding (Fin c × m.Half) T.d)
include h

lemma which :
    s.Got (t+6) (fun ω => rows (Binary q) (a ω).which) := by
  obtain ⟨_,_,_,_⟩ := h.src
  obtain ⟨_,_,_,_⟩ := h.dst
  refine rows_occ (t:=t+4) _ h.dem h.colors ?_
  intro d j
  change m.Dem at d
  exact ((h.arc d.2 j).reps.tag (s.static (fun _ => d.1))).up

variable (e : Bool)

lemma loc :
    s.Got (t+2) (fun ω => rows (Binary q) ((a ω).loc e)) := by
  exact rows_occ _ h.point h.colors (fun p j => (h.img e j (m.assign e p)).reps)

lemma bank_aux (E : m.Edge) (j : Fin c) :
    s.Adr (Binary q) (t+8)
      (fun ω (x : Row (Binary q) T.Cell) => (a ω).bankAt e pad E (pair (j,x) (0:Binary q))) := by
  obtain ⟨_,_,_,_⟩ := h.dst
  have hp := (h.img e j (m.assign e (m.sup E false))).reps
  unfold Atlas.bankAt
  by_cases h : E.1 = e
  · simp only [_root_.ite_eq_left h]
    exact hp.inl.up
  · simp only [_root_.ite_eq_right h]
    exact (hp.tag (s.static (fun _ => pad.slot (j,E.2)))).inr.up

lemma bank :
    s.Got (t+10) (fun ω => rows (Binary q) ((a ω).bank e pad)) := by
  exact rows_occ _ h.edge h.colors (fun E j => h.bank_aux pad e E j)

include pad in
lemma places :
    s.Got (t+60) (fun ω => rows (Binary q)
      (fun i => (a ω).move e ((g ω).place i))) := by
  have so : Nat.card (m.frame S T c).O ≤ b.W 16410 := by
    obtain ⟨_,_,_,_⟩ := h.dst
    have := h.colors
    change Nat.card (Fin c × T.B × Binary T.h) ≤ _
    board_size
  have hh := read_placed (fun ω => (a ω).layout pad) e h.src h.dst so
    h.point h.dem h.which (h.loc e)
  exact hh.up

include pad in
lemma move :
    s.Got (t+60) (fun ω => rows (Binary q) ((a ω).move e)) := by
  let i : Fin S.d := ⟨0, S.dpos⟩
  exact (h.places pad e).reindex (fun x => (false,i,x))

include pad in
lemma bypass :
    s.Got (t+63) (fun ω => rows (Binary q) ((a ω).bypass e)) := by
  obtain ⟨_,_,_,_⟩ := h.src
  obtain ⟨_,_,_,_⟩ := h.dst
  have hp := (h.places pad e).reps
  exact ((hp.reindex (fun x : Row (Binary q) S.Arc => (true,x))).inl (Y:=T.Arc)).got

lemma strand (z : Fin c × m.Half) :
    s.Adr (Binary q) (t+40)
      (fun ω (x : T.B) => ((a ω).strand e z).step (x,0)) := by
  obtain ⟨_,_,_,_⟩ := h.dst
  let r (i : Bool) := m.assign e (m.sup (!e,z.2) i)
  have hx := s.address (Binary q) (fun x : T.B => ((x,0) : T.Cell))
  have hx' := hx.viaInv (fun ω => (a ω).img e z.1 (r false)) (h.img e z.1 (r false))
    (fun ω => (a ω).img_shift e z.1 (r false))
  exact (hx'.via (h.img e z.1 (r true)) (fun ω => (a ω).img_shift e z.1 (r true))).up

lemma grid :
    s.Got (t+47) (fun ω => gridCode ((a ω).grid e pad)) :=
  read_grid (t:=t+40) h.dst _ (fun i => h.strand e (pad.get i))

lemma routing :
    s.Got (t+70) (fun ω => routingCode ((a ω).routing e pad)) := by
  have hp := (h.bypass pad e).pair (h.bank pad e)
  exact ((h.grid pad e).pair ((h.move pad e).pair ((h.loc e).pair hp))).up

theorem layout :
    s.Got (t+75) (fun ω => layoutCode ((a ω).layout pad)) := by
  have hr : s.Got (t+71) (fun ω e => routingCode ((a ω).routing e pad)) :=
    Got.pi (t:=t+70) (fun e => h.routing pad e)
  exact (h.which.pair hr).up

end Plates
end Six
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
