module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.GridOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierNat
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Repack provider proof

The rest is public readability (planner DSL) and assembly.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack

open Finset
open scoped Classical

open Source Rows RowAPI

namespace Spec
variable (p : Spec)

abbrev tape : Source p.bd p.Input := Source.of p.bd (packCode p.probe)

lemma tape_in : p.tape.Got 0 (packCode p.probe) := p.tape.input

/-- Keep all size atoms for the board-size tactic. -/
structure Room : Prop where
  x : p.X < 2 ^ p.bd.H
  factor_le : Pack.factor p.S.d p.r ≤ p.bd.H
  degree : p.S.d ≤ p.bd.H
  base : Nat.card p.B ≤ p.bd.M
  hi : Nat.card (Binary p.S.h) ≤ p.bd.H
  low : Nat.card p.L ≤ p.bd.K
  short : Nat.card p.H ≤ p.bd.H
  word : Nat.card p.T ≤ p.bd.H
  q : p.q ≤ p.bd.H
  height : p.S.h ≤ p.bd.H
  r : p.r ≤ p.bd.H

namespace Room
variable {p} (h : p.Room)
include h

lemma grid : p.tape.HasGrid 0 (fun i => i.g) :=
  ⟨Small.manageable ⟨h.degree, h.hi, h.low, h.base⟩, p.tape_in.fst⟩

/-! ## Statistics -/

lemma total_bound (i : p.Input) (j : p.probe.I) (l : p.L) :
    p.probe.laneTotal i.w j l < p.bd.cap 2 := by
  cases h
  unfold Probe.laneTotal
  apply Board.cap_sum_lt (d := 1)
  · intro _
    exact (i.width _).trans_lt ((show p.bd.H ≤ p.bd.L by board_size).trans_lt p.bd.cap_gt)
  · rw [card_univ, Fintype.card_fin]
    board_size

lemma totals : p.tape.Amt 0 3 (fun i => p.probe.total i.w) := by
  refine ⟨p.tape_in.snd.fst, fun i j => ?_⟩
  exact Board.cap_sum_lt _ (h.total_bound i j) _ (by cases h; rw [card_univ]; board_size)

lemma squares : p.tape.Amt 0 5 (fun i => p.probe.square i.w) := by
  refine ⟨p.tape_in.snd.snd, fun i j => ?_⟩
  unfold Probe.square
  apply Board.cap_sum_lt (d := 4)
  · intro l
    rw [pow_two]
    exact Board.cap_mul_lt (h.total_bound i j l) (h.total_bound i j l)
  · cases h; rw [card_univ]; board_size

lemma heavy_read : p.tape.Got 10 p.heavy := by
  have hh := h
  cases hh
  have masses := (h.totals.reindex (fun z : p.Table × p.H => (p.first,z))).rowSum
    |>.cong (y := p.mass) (fun i t => (p.mass_probe i _ t).symm)
  have bases := (masses.reindex Prod.swap).rowSum
  have left := (p.tape.numeral (I := p.B) (factor p.S.d p.r)).mul
    ((p.tape.const (fun _ => p.X)).amt (d := 1) (fun _ _ => by rw [Board.cap_one]; exact h.x))
  exact (left.lt ((p.tape.numeral p.N).mul bases)).up

lemma cost_read : p.tape.Amt 10 9 p.cost := by
  have hh := h
  cases hh
  have scores := (h.squares.reindex
    (fun z : (p.J × p.Table) × p.H => (z.1.1,z.1.2,z.2))).rowSum.rowSum
  have nums := (p.tape.const (fun j : p.J => j.val)).amt1 (fun _ j =>
    j.isLt.le.trans (by board_size))
  exact (nums.add ((p.tape.numeral p.count).mul scores)).up

lemma best_read : p.tape.Reg 30 (fun i (_ : Unit) => p.best i) := by
  have hh := h
  cases hh
  have worse := ((h.cost_read.reindex Prod.snd).lt (h.cost_read.reindex Prod.fst)).or_rows
    (fun i j => decide (p.best i ≠ j)) (fun i j => by
      simp [p.best_eq_iff])
  have zero := p.tape.numeral (I := p.J) 0
  have ids := (p.tape.static (fun j : p.J => j)).amt
  refine ((zero.branch ids worse).sum.got.cong ?_).up
  intro i
  funext _
  simp

/-! ## Depth propagation -/

lemma neighbors :
    p.tape.Reg 8 (fun i (u : p.B × p.Dir) => p.neighbor i u.2 u.1) := by
  have hh := h
  cases hh
  have r : p.tape.Reg 8 (fun i (u : p.Dir × p.B) => p.neighbor i u.1 u.2) := by
    apply Reg.pi (t := 7)
    rintro (_ | ⟨_ | _,c⟩)
    · exact (p.tape.static id).up
    · exact (h.grid.bases.reindex (Prod.mk c)).up
    · exact (h.grid.backs.reindex (Prod.mk c)).up
  exact r.reindex Prod.swap

lemma bad_read (n : ℕ) : p.tape.Got (n*8+10) (fun i => p.bad i n) := by
  induction n with
  | zero => simpa only [bad] using h.heavy_read
  | succ n ih =>
    have hh := h
    cases hh
    exact ((ih.gather h.neighbors (p.bd.bool4.fits _)).or_rows _
      (fun i => p.bad_succ i n)).up (by omega)

lemma depth_read (n : ℕ) (hn : n ≤ p.r) :
    p.tape.Got (n*8+10) (fun i => p.depth i n) := by
  have hh := h
  cases hh
  induction n with
  | zero =>
    exact ((p.tape.const (fun _ => 0)).cong (fun _ => funext fun _ => (p.depth_zero ..).symm)).up
  | succ n ih =>
    have hn' : n ≤ p.r := Nat.le_of_succ_le hn
    have dp := (ih hn').amt1 (fun i b => (p.depth_le i n b).trans (hn'.trans (by board_size)))
    have inc := ((h.bad_read n).unary Bool.not).toNat
    exact ((dp.add inc).got.cong (fun _ => funext fun _ => (p.depth_succ ..).symm)).up (by omega)

end Room

abbrev Depth := Fin (p.r+1)

def depthFin (i : p.Input) (b : p.B) : p.Depth :=
  ⟨p.k i b, Nat.lt_succ_of_le (p.k_le i b)⟩

lemma parseFin {I : Type} [Finite I] {n t : ℕ} {f : p.Input → I → Fin n}
    (r : p.tape.Got t (fun i b => (f i b).val))
    (hn : n ≤ p.bd.L := by board_size)
    (hI : Nat.card I ≤ p.bd.L := by board_size) :
    p.tape.Reg (t+2) f :=
  r.parse Fin.val Fin.val_injective
    (Fits.nat fun a => a.isLt.trans_le (hn.trans
      (p.bd.cap_gt.le.trans (Board.cap_wide (by decide)))))

namespace Room
variable {p} (h : p.Room)
include h

lemma depths : p.tape.Reg (p.r*8+12) p.depthFin := by
  have hh := h
  cases hh
  exact p.parseFin (h.depth_read p.r le_rfl)

/-! ## Slotting by prefix -/

lemma labels : p.tape.Reg (p.r*8+20) (fun i (l : p.Label) => p.label i l.1 l.2) := by
  have hh := h
  cases hh
  exact (((p.tape.static (fun l : p.Label => l)).pair (h.depths.reindex Prod.fst)).map
    (fun z => (z.1.1, cut z.2 z.1.2))).up

lemma validity : p.tape.Got (p.r*8+20) p.valid := by
  have hh := h
  cases hh
  exact (((p.tape.static (fun l : p.Label => l)).pair (h.depths.reindex Prod.fst)).test
    (fun z => decide (cut z.2 z.1.2 = z.1.2))).up

lemma slots : p.tape.Reg (p.r*8+30) (fun i (l : p.Label) => p.slot i l.1 l.2) := by
  have hh := h
  cases hh
  have offsets := (h.validity.reindex p.index.symm).toNat.prefix
  exact (p.parseFin (offsets.gather (h.labels.map p.index)).got).up

end Room

def edgeFin (i : p.Input) (z : p.Record) : p.Depth :=
  ⟨p.edgeDepth i z.1, lt_of_le_of_lt (min_le_left ..) (p.depthFin i z.1.2).isLt⟩

namespace Room
variable {p} (h : p.Room)
include h

/-! ## Matching keys -/

lemma edges : p.tape.Reg (p.r*8+22) p.edgeFin := by
  have hh := h
  cases hh
  have start := h.depths.reindex (fun z : p.Record => z.1.2)
  have finish := (h.depths.gather h.grid.bases).reindex (fun z : p.Record => z.1)
  let f (d : p.Depth × p.Depth) : p.Depth :=
    ⟨min d.1.val d.2.val, lt_of_le_of_lt (min_le_left ..) d.1.isLt⟩
  exact ((start.pair finish).map f).up

lemma colors : p.tape.Reg (p.r*8+30) p.color := by
  have hh := h
  cases hh
  exact (((p.tape.static id).pair h.edges).map
    (fun z => p.dye (flag z.2 z.1.2, z.1.1.1))).up

lemma canonical :
    p.tape.Got (p.r*8+30) (fun i z => decide (p.canon i z = z)) := by
  have hh := h
  cases hh
  exact (((p.tape.static id).pair h.edges).test
    (fun z => decide ((z.1.1, cut z.2 z.1.2) = z.1))).up

lemma endpoints (b : Bool) : p.tape.Reg (p.r*8+35) (fun i => p.endpoint i b) := by
  have hh := h
  cases hh
  cases b
  · exact (h.slots.reindex (fun z : p.Record => (z.1.2,z.2))).up
  · have words := (((h.grid.offsets.map p.word).reindex Prod.fst).pair
      (p.tape.static (fun z : p.Record => z.2))).map (fun z => z.1 + z.2)
    exact (h.slots.gather ((h.grid.bases.reindex Prod.fst).pair words)).up

lemma keys (b : Bool) : p.tape.Reg (p.r*8+40) (fun i => p.key i b) := by
  have hh := h
  cases hh
  exact (h.colors.pair (h.endpoints b)).up

lemma finds (b : Bool) : p.tape.Reg (p.r*8+60) (fun i => p.find i b) := by
  have hh := h
  cases hh
  have forward := ((h.keys b).map some).branch (p.tape.static (fun _ => none)) h.canonical
  refine (forward.inverse_partial _ ?_).up
  intro i z k
  simp [p.find_eq]

/-! ## Grid -/

lemma perms_by_layer (b : Bool) :
    p.tape.Reg (p.r*8+75) (fun i (k : p.Key) => p.perm i k.1 (b,k.2)) := by
  have hh := h
  cases hh
  have fallback := p.tape.static (fun k : p.Key => p.vertical (b,k.2))
  let dummy : p.House := (b,⟨0, Nat.mul_pos (by decide) Fintype.card_pos⟩)
  have next := ((h.endpoints (!b)).map (fun x => p.vertical (!b,x))).orElse dummy
  have r := (next.gather (h.finds b)).branch fallback ((h.finds b).test Option.isSome)
  refine (r.cong ?_).up
  intro i k
  change _ = p.vertical (p.swap i k.1 (b,k.2))
  simp only [swap, Prod.mk.eta]
  cases p.find i b k <;> rfl

lemma perms : p.tape.Reg (p.r*8+76)
    (fun i (z : p.Dye × p.House) => p.perm i z.1 z.2) := by
  have r : p.tape.Reg (p.r*8+76)
      (fun i (w : Bool × p.Key) => p.perm i w.2.1 (w.1,w.2.2)) := by
    apply Reg.pi (t := p.r*8+75)
    intro b
    exact h.perms_by_layer b
  exact r.reindex (fun z : p.Dye × p.House => (z.2.1,z.1,z.2.2))

lemma displacements : p.tape.Reg (p.r*8+70)
    (fun i (z : p.Dye × p.House) => p.displace i z.1 z.2) := by
  have hh := h
  cases hh
  have raw := ((h.best_read.reindex (fun _ => ())).pair h.grid.offsets).map
    (fun z => p.rest z.1 z.2)
  have index := (h.finds false).reindex (fun z : p.Dye × p.House => (z.1,z.2.2))
  refine ((((raw.reindex Prod.fst).orElse 0).gather index).cong ?_).up
  intro i z
  unfold displace
  cases p.find i false (z.1,z.2.2) <;> rfl

lemma new_grid : p.tape.Got (p.r*8+80)
    (fun i => gridCode (p.grid i)) := by
  refine ((h.perms.got.zip h.displacements.got).cong ?_).up
  intro i
  funext z
  rw [gridCode, Spec.grid, Grid.ofBase_base, Grid.ofBase_offset]

/-! ## Movement -/

lemma moves : p.tape.Got (p.r*8+50) (fun i => rows p.L (p.move i)) := by
  have hh := h
  cases hh
  let v : Row p.L p.S.Cell → p.S.Cell := fun r => pair r 0
  have bases := (h.slots.reindex (fun r => ((v r).1, p.word (v r).2))).map
    (fun s => (false,s))
  have lanes := ((h.best_read.reindex (fun _ => ())).pair
    (p.tape.static (fun r => (v r).2))).map (fun z => p.rest z.1 z.2)
  exact (((lanes.map Prod.fst).addrEnd (lanes.map Prod.snd)).tag bases).got.up

lemma bypass : p.tape.Got (p.r*8+70)
    (fun i => rows p.L (p.routing i).bypass) := by
  have hh := h
  cases hh
  let e : Row p.L p.S.Arc → p.S.Arc := fun r => pair r 0
  have v := (p.tape.address p.L (fun r => (e r).2)).via h.moves p.move_shift
  have c := h.colors.reindex (fun r => p.recOf (e r))
  exact ((v.tag c).inr (X := p.dst.Cell)).got.up

lemma locations : p.tape.Got (p.r*8+120)
    (fun i => rows p.L (p.loc i)) := by
  have hh := h
  cases hh
  have : Nat.card Motif.point.P ≤ p.bd.H := by
    change Nat.card Unit ≤ _
    board_size
  let a : Row p.L p.frame.Role → p.frame.Role := fun r => pair r 0
  have v := h.grid.place (p.tape.address p.L (fun r => p.toInc (a r).2))
  exact (v.via h.moves p.move_shift).got.up

lemma routing_read : p.tape.Got (p.r*8+130)
    (fun i => routingCode (p.routing i)) := by
  have bank := p.tape.const
    (rows p.L (fun s : p.frame.Sup => (Empty.elim s.1 : p.dst.Bank)))
  exact (h.new_grid.pair (h.moves.pair (h.locations.pair (h.bypass.pair bank)))).up

lemma read : p.tape.Got (p.r*8+140) (fun i => layoutCode (p.layout i)) :=
  ((p.tape.const (rows p.L p.which)).pair (h.routing_read.repeatOn Bool)).up

end Room

lemma room (hx : p.X < 2 ^ p.bd.H) (hf : factor p.S.d p.r ≤ p.bd.H)
    (hs : Small p.bd p.S) : p.Room := by
  have sub (n : ℕ) (hn : n ≤ p.S.h) : Nat.card (Binary n) ≤ p.bd.H := by
    refine le_trans ?_ hs.high
    simpa only [Nat.card_eq_fintype_card, Binary.card] using
      Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact ⟨hx, hf, hs.degree, hs.base, hs.high, hs.low, sub _ (Nat.sub_le ..), sub _ p.high,
    hs.lowNat, hs.highNat, p.high.trans hs.highNat⟩
end Spec

lemma cap_exists (d r : ℕ) : ∃ cap,
    8 ≤ cap ∧ 2 * d * 2^r ≤ cap ∧ r ≤ cap ∧ 2^r ≤ cap ∧
    8 * d * factor d r ≤ cap ∧ factor d r ≤ cap ∧ r*8+140 ≤ cap := by
  use 2 * d * 2^r + 2^r + 8 * d * factor d r + factor d r + r*8 + 140
  generalize 2^r = a
  omega

lemma repack (d : ℕ) (η : ℝ) (hη : 0 < η) : Repack d (2*d) 8 η := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (32/η) (show (1 : ℝ) < 2 from one_lt_two)
  obtain ⟨cap,h8,crowd,rc,count,cutoff,fac,time⟩ := cap_exists d r
  refine ⟨cap, ?_⟩
  intro bd hcap q S hd hhigh hs _ X xpos hx
  subst d
  let p : Spec := ⟨q,S,r,rc.trans hhigh,X,xpos,bd⟩
  have room := p.room hx (fac.trans hcap) hs
  have hR : p.R = 2^r := Binary.card _
  have small : 32 ≤ η * p.R := by
    rw [hR, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    exact (div_le_iff₀ hη).mp hr.le
  exact ⟨p.frame, p.probe, p.fits_frame cap _ rfl h8 (by rw [hR]; exact crowd) rc,
    p.fits_probe cap (hR.trans_le count), p.layout,
    fun i => p.packed i cap cutoff η small, room.read.up time⟩

public theorem provider : HasRepacks := by
  intro i _
  refine ⟨i+1,8,Nat.succ_pos _, by norm_num, ?_⟩
  rw [pow_succ']
  exact repack _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack
