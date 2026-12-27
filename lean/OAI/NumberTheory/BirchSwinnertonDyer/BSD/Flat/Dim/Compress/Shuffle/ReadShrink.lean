module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierNat

/-!
# Layout readability for shrinking

Here we fill in the low-level planner obligations in the shrink
construction (see `Shrink`):

* greedy antenna assignments as the unique solution of readable
  constraints; no need to iterate through a number of vertices
  while charging array-level costs
* tweak offsets by assembling a table at each vertex
* arc placement and position permutations by coordinates and walks.

Only the last item uses the atlas interface from `Read`.

First two items use table lookups. The number of queries is fixed
per shrink step type (depends on input degree): we can capture
even whole query tables in small registers. All sizes of this
sort are absorbed into the lower bound on the board parameter.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

open Rows RowAPI Source

variable {q : ℕ} {S : Shape q} {b : Board} {t u : ℕ}
variable {Ω I : Type} {s : Source b Ω}

/-- Assembling small tables. -/
lemma read_table {J α : Type} [Finite I] [Finite J] [Finite α]
    {x : Ω → I → J → α} (hx : ∀ j, s.Reg t (fun ω i => x ω i j))
    (si : Nat.card I ≤ b.L := by board_size)
    (sj : Nat.card J ≤ b.H := by board_size)
    (sa : Nat.card α ≤ b.L := by board_size)
    (st : Nat.card (J → α) ≤ b.L := by board_size) :
    s.Reg (t+3) x := by
  let := Fintype.ofFinite J
  have hall : s.Got (t+1) (fun ω j i => num (x ω i j)) :=
    Got.pi (fun j => (hx j).got)
  have hr := (hall.uncurry.reindex Prod.swap).curry
  refine hr.parse (fun a j => num (a j)) ?_ ?_
  · exact fun _ _ h => funext (fun j => num_inj (congrFun h j))
  · refine (Fits.pi (m:=fun _ => b.H) (fun j => ?_)).mono ?_
    · exact (Board.fits_num sa).pull (fun (a : J → α) => a j)
    · simp
      exact (Nat.mul_le_mul_right _ (Board.card_as_nat sj)).trans (by
        rw [← pow_two]; exact Nat.pow_le_pow_right (b.one 1) (by decide))

namespace Shrink

/-! ## Sizes -/

variable (p : Shrink)

def cap (d : ℕ) : ℕ :=
  let I := Bool × Fin d
  let J := I × p.Stamp × p.Stamp
  let tags := max (Nat.card p.Tag) (Nat.card p.Zed)
  let palette := max (Nat.card p.Antenna) (Nat.card p.Key)
  let tables := max (max (Nat.card I) (Nat.card J))
    (max (Nat.card (I → p.Antenna)) (Nat.card (J → p.Key)))
  let motif := max (Nat.card p.six.Dem) (max (Nat.card p.six.Point) (Nat.card p.six.Edge))
  max (max (max tags palette) tables) (max motif p.d')

namespace Build
variable {p} (f : p.Build S)

structure Room (b : Board) : Prop where
  small : Small b S
  high : Nat.card (Binary f.plane.t) ≤ b.H
  tag : Nat.card p.Tag ≤ b.H
  zed : Nat.card p.Zed ≤ b.H
  antenna : Nat.card p.Antenna ≤ b.H
  key : Nat.card p.Key ≤ b.H
  slot : Nat.card S.Slot ≤ b.H
  query : Nat.card (Query p S) ≤ b.H
  tableA : Nat.card (S.Slot → p.Antenna) ≤ b.H
  tableK : Nat.card (Query p S → p.Key) ≤ b.H
  dem : Nat.card p.six.Dem ≤ b.H
  point : Nat.card p.six.Point ≤ b.H
  edge : Nat.card p.six.Edge ≤ b.H
  degree : p.d' ≤ b.H

lemma room (sm : Small b S) (large : p.cap p.d ≤ b.H) : f.Room b := by
  rw [← f.degree] at large
  simp only [cap, max_le_iff] at large
  obtain ⟨⟨⟨⟨t,z⟩,a,k⟩,⟨i,j⟩,ta,tk⟩,⟨d,w,e⟩,hd⟩ := large
  have sh : Nat.card (Binary f.plane.t) ≤ b.H :=
    (card_binary (le_add_self.trans_eq f.high.symm)).trans sm.high
  exact ⟨sm,sh,t,z,a,k,i,j,ta,tk,d,w,e,hd⟩

namespace Room

variable {f} (h : f.Room b)
include h

lemma dst : Manageable b f.dst := by
  refine ⟨h.degree,h.high,h.small.low,?_⟩
  change Nat.card (S.B × p.Zed) ≤ _
  have := h.small.base
  have := h.zed
  board_size

lemma grid : (publicGrid b S).HasGrid 0 (fun g => g) := has_grid h.small

/-! ## Antenna assignment -/

lemma neighbors (c : S.Slot) :
    (publicGrid b S).Reg 60 (fun g x => nbr g c x) := by
  obtain ⟨⟩ := h.small
  exact (read_slot h.grid c ((publicGrid b S).static id)).rows

lemma rank {x : Grid S → S.B → S.B} (hx : (publicGrid b S).Reg t x) :
    (publicGrid b S).Amt (t+2) 1 (fun g i => order S (x g i)) := by
  obtain ⟨⟩ := h.small
  have hs : Fintype.card S.B ≤ b.L := by board_size
  have ho (y) : order S y ≤ b.L := (Fintype.equivFin S.B y).isLt.le.trans hs
  have he := hx.emit (order S) (Fits.nat (fun y => (ho y).trans_lt b.wide_gt))
  exact he.amt1 (fun _ _ => ho _)

lemma entry (c : S.Slot) :
    ((publicGrid b S).guess S.B p.Antenna).Reg 70
      (fun w x => if order S (nbr w.1 c x) < order S x then w.2 (nbr w.1 c x) else 0) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  let s := publicGrid b S
  let s' := s.guess S.B p.Antenna
  have n := h.neighbors c
  have lt := (h.rank n).lt (h.rank (s.static id))
  have y := (s.guess_y S.B p.Antenna).gather (n.guess S.B p.Antenna)
  refine ((y.branch (s'.static (fun _ => 0)) (lt.guess S.B p.Antenna)).cong ?_).up
  intro w x
  simp

lemma greedy_code :
    ((publicGrid b S).guess S.B p.Antenna).Reg 75
      (fun w => f.greedy w.1 w.2) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have table := read_table (fun c => h.entry c)
  exact table.map f.chooseAntenna

lemma antenna_code :
    (publicGrid b S).Reg 77 (fun g => f.antenna g) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  apply solveReg _ ((publicGrid b S).guess_y S.B p.Antenna) h.greedy_code
  intro g y
  constructor
  · intro e
    exact funext (f.antenna_unique g y (congrFun e))
  · rintro rfl
    exact funext (f.antenna_eq g)

/-! ## Offsets and tweaks -/

lemma offset_code (c : S.Slot) :
    (publicGrid b S).Reg 60 (fun g => offset g c) := by
  obtain ⟨⟩ := h.small
  exact (read_slot h.grid c ((publicGrid b S).static id)).lanes

lemma t_code (c : S.Slot) :
    (publicGrid b S).Reg 62 (fun g => f.plane.tOff g c) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  exact (h.offset_code c).map (fun v => (f.plane.axes v.1).1)

lemma z_code (c : S.Slot) :
    (publicGrid b S).Reg 62 (fun g => f.plane.zOff g c) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  exact (h.offset_code c).map (fun v => (f.plane.axes v.1).2.1)

lemma a_code (j : p.Color) (e : Bool) :
    (publicGrid b S).Reg 62 (fun g => f.aOff g j e) := by
  cases e
  · exact ((publicGrid b S).static (fun _ => (0:p.Zed))).up
  · exact h.z_code (f.out j)

lemma forbidden_code (i : Query p S) :
    (publicGrid b S).Reg 90 (fun g x => f.forbidden g x i) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have z₁ := h.a_code i.2.1.2 i.2.1.1
  have z₂ := (h.a_code i.2.2.2 i.2.2.1).gather (h.neighbors i.1)
  have data := h.antenna_code.pair (z₁.pair (z₂.pair (h.z_code i.1)))
  exact (data.map (fun ⟨a,x,y,z⟩ => x a - (y a + z a))).up (u:=90)

lemma tweakKey_code :
    (publicGrid b S).Reg 95 (fun g => f.tweakKey g) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have table := read_table (fun i => h.forbidden_code i)
  exact table.map f.chooseKey

lemma delta_code (e : Bool) :
    (publicGrid b S).Reg 100 (fun g x => f.delta g x e) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  let d (u : p.Antenna × p.Key) : p.Zed :=
    fun a => if e ∧ a = u.1 then u.2 else 0
  exact (h.antenna_code.pair h.tweakKey_code).map d

lemma encode_code (c : S.Slot) (u v : p.Stamp) (w : p.Free) :
    (publicGrid b S).Reg 90 (fun g x => f.encode g x c u v w) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have a := h.antenna_code
  have data := a.pair ((a.gather (h.neighbors c)).pair (h.t_code c))
  exact (data.map (fun d => p.plug d.1 d.2.1 d.2.2 u v w)).up

/-! ## Site-position permutations -/

lemma rows_size : Nat.card f.plane.SiteRow ≤ b.L := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  board_size

omit h in
lemma site0 :
    (publicGrid b S).Adr (Binary q) 0
      (fun _ (x : f.plane.SiteRow) => (pair x (0:Binary q) : f.Site)) :=
  (publicGrid b S).address _ _

lemma tweak_code (e : Bool) :
    (publicGrid b S).Got 120 (fun g => rows (Binary q) (f.tweak g e)) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  let adjust (z : p.Zed × f.Site) : f.Site :=
    ((z.2.1.1,z.1 + z.2.1.2),z.2.2)
  have d := (h.delta_code e).reindex (fun x : f.plane.SiteRow => x.1.1)
  have y := ((site0 (f:=f)).tag d).map adjust (fun _ _ => rfl)
  exact y.got.up

section
variable {x : Grid S → f.plane.SiteRow → f.Site}
    (hx : (publicGrid b S).Adr (Binary q) t x)
include hx

lemma hop (c : S.Slot) :
    (publicGrid b S).Adr (Binary q) (t+60)
      (fun g i => f.plane.hop g c (x g i)) :=
  (read_hop f.plane h.grid h.zed h.high
    ((publicGrid b S).static (fun _ => c)) hx h.rows_size).up

lemma anchor (j : p.Color) (e : Bool) :
    (publicGrid b S).Adr (Binary q) (t+60)
      (fun g i => f.anchor g j e (x g i)) := by
  cases e
  · exact hx.up
  · exact h.hop hx (f.out j)

lemma drift (e : Bool) (v : p.Stamp) :
    (publicGrid b S).Adr (Binary q) (t+210)
      (fun g i => f.drift g e v (x g i)) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have y := hx.viaInv _ (h.tweak_code v.1) (fun _ _ _ => rfl)
  exact (h.anchor y v.2 (e && v.1)).up

end

lemma endD_code (e : Bool) (j : p.Color) (l : p.Label) :
    (publicGrid b S).Got 390 (fun g => rows (Binary q) (f.endD g e j l)) :=
  (h.drift (h.hop (h.tweak_code true).reps (f.slot l j)) e (p.right l)).got

lemma img_code (e : Bool) (j : p.Color) (r : p.six.Loc) :
    (publicGrid b S).Got 390 (fun g => rows (Binary q) (f.img g e j r)) := by
  rcases r with t|i
  · exact (h.anchor site0 j t).got.up
  · exact h.endD_code e j (p.cd i)

/-! ## Arc assignment -/

lemma start_code (l : p.Label) (j : p.Color) :
    (publicGrid b S).Got 140 (fun g => rows (Binary q) (f.start g l j)) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have a := h.encode_code (f.slot l j) (p.left l j) (p.right l) (p.free l)
  have y := (h.tweak_code (p.thin l)).reps.tag
    (a.reindex (fun x : f.plane.SiteRow => x.1.1))
  exact (y.map f.plane.cut.symm f.plane.cut_shift.symm).got.up

lemma chosen_code (l : p.Label) (j : p.Color) :
    (publicGrid b S).Got 200 (fun g => rows (Binary q) (f.chosen g l j)) := by
  obtain ⟨⟩ := h.small
  obtain ⟨⟩ := id h
  have y := h.grid.inc ((publicGrid b S).static (fun _ => f.slot l j))
    (h.start_code l j).reps
  exact y.snd.got.up

/-! ## Assembly -/

lemma plates : Six.Plates (publicGrid b S) 390 (fun g => f.atlas g) where
  src := h.small.manageable
  dst := h.dst
  colors := f.degree.symm.trans_le h.small.degree
  dem := h.dem
  point := h.point
  edge := h.edge
  arc l j := (h.chosen_code l j).up
  img := h.img_code

theorem read :
    (publicGrid b S).Got 465 (fun g => layoutCode (f.layout g)) :=
  h.plates.layout p.pad

end Room
end Build
end Shrink

theorem shrink_reads (p : Shrink) :
    ∃ C : ℕ, ∀ (b : Board), C ≤ b.H →
    ∀ {q : ℕ} (S : Shape q), Small b S → Nonempty (Grid S) →
    ∀ f : p.Build S, Reads (b.tier C) gridCode (fun g => layoutCode (f.layout g)) := by
  refine ⟨max (p.cap p.d) 465,?_⟩
  intro b hb q S sm _ f
  exact (f.room sm ((le_max_left ..).trans hb)).read.up (le_max_right ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
