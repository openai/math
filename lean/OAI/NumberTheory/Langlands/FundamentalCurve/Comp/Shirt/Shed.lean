module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Lining
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard.LoomYard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt.Pump

/-! Active summand geometry. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type}

namespace Shirt.Valid
variable (d : s.Valid) {I K : Box L} (w : ℝ)
include d

lemma thread (l : K ≤ I) :
    Thread (Y.bolt.resG I K w) (s.curtain K w) (s.curtain I w) :=
  ⟨Mor.sends_iff_push.mp (d.res w l),Mor.sends_iff_push.mp (d.res_dim w l)⟩

lemma inc_monic (l : K ≤ I) : (s.inc I K w).Monic := by
  have k : (s.inc I K w ≫ₐ (s.active I w).incl).Monic := by
    rw [Shirt.inc,pinch_incl (d.res w l)]
    exact (Sb.incl_monic _).seq ((Y.valid 1).resG_monic l w)
  intro x y h
  exact k (by simp [h])

lemma inc_range (l : K ≤ I) :
    (s.active I w).incl.pull (Y.bolt.resG I K w).range =
      (s.inc I K w).range := by
  apply le_antisymm
  · intro x hx
    rw [Mor.mem_pull] at hx
    obtain ⟨y,e⟩ := hx
    refine ⟨tuckIn (s.curtain K w) y,Sb.incl_monic _ ?_⟩
    rw [←Mor.seq_apply,Shirt.inc,pinch_incl (d.res w l),Mor.seq_apply,←Mor.seq_apply _ _ y,
      tuckIn_incl, ←Mor.seq_apply,(d.thread w l).iris,Mor.seq_apply,e]
    exact (iris_self _).mpr ((Sb.range_incl _).le ⟨_,rfl⟩)

  · rw [←Mor.push_le_iff,←Mor.range_seq, Shirt.inc,pinch_incl (d.res w l)]
    exact Mor.range_seq_le ..

variable [ETape.StructureAPI]

lemma keeps (x y) {h} (k : h ≤ I.age) :
    (s.curtain I w).Keeps ((SlotBand.panel (Y.valid 1) I w).tile x y h) := by
  refine Fresco.tile_induction _ _ _ _ k _ (keeps_bot _) (fun K l _ _ _ => ?_)
  change (s.curtain I w).Keeps (Y.bolt.resG I K w).range
  rw [←Mor.push_top]
  exact (d.thread w l).keeps (keeps_top _)

variable (e : ι ↪ ℕ) (r : Tax I)

lemma closed : (Y.loom e 1 w r).Closed (s.curtain I w) where
  age _ := d.keeps w _ _ (r.le _)
  band _ := ⟨d.keeps w _ _ le_rfl, d.keeps w _ _ le_rfl⟩
  pkt _ := d.external _ _ _

/-- Loom in the active summand. -/
abbrev shed : Loom (d.clean I w).gen ι := (d.closed w e r).inside

/-- All axes, not just selected indices. -/
abbrev spindle (I w i) := Lining.smaller (d.external I w i)



lemma age_cell (l : K ≤ I) (u) (lo : K.band.lo = I.band.lo)
    (hi : K.band.hi = I.band.hi) (j : r.clock u = K.age) :
    (d.shed w e r).base.age u = (s.inc I K w).range := by
  change (s.active I w).incl.pull
    ((SlotBand.panel (Y.valid 1) I w).tile I.band.lower I.band.upper (r.clock u)) = _
  rw [j,Fresco.tile_cell _ K ((coord_left le_rfl).trans lo.symm)
    ((coord_right le_rfl).trans hi.symm)]
  exact d.inc_range w l

lemma floor_bin (i : Strip) :
    ((d.shed w e r).base.band.bin i).lit =
      (s.active I w).incl.pull ((SlotBand.panel (Y.valid 1) I w).tile i.lo i.hi I.age) := by
  rw [←Fresco.bin _ r]
  change _ ⊓ _ = (s.active I w).incl.pull (_ ⊓ _)
  rw [Mor.pull_inf]
  rfl

end Shirt.Valid

namespace Shirt
variable {u w : ℝ}
  {f : (I : Box L) → Mor (Y.bolt.S I w).gen (Y.bolt.S I u).gen} {D : Box L → B.R.Twist}
  [ETape.StructureAPI]

omit [Full B.R] [Fintype G] in
lemma Pump.tile (m : s.Pump f D) (I) (x y) {h} (k : h ≤ I.age) :
    (f I).push ((SlotBand.panel (Y.valid 1) I w).tile x y h) ≤
      (SlotBand.panel (Y.valid 1) I u).tile x y h := by
  unfold Fresco.tile
  split

  · change (f I).push (Y.bolt.resG I _ w).range ≤ (Y.bolt.resG I _ u).range
    rw [←Mor.range_seq,m.nat (Fresco.index_le _ _ k)]
    exact Mor.range_seq_le ..
  · simp

lemma Pump.shed (m : s.Pump f D) (d : s.Valid) (e : ι ↪ ℕ) {I} (r : Tax I) :
    (d.shed w e r).Maps (d.shed u e r)
      (pinch (s.active I w) (s.active I u) (f I)) := by
  have thru {X Z} (h : (f I).push X ≤ Z) :
      (pinch (s.active I w) (s.active I u) (f I)).push ((s.active I w).incl.pull X) ≤
        (s.active I u).incl.pull Z := by
    rw [←Mor.push_le_iff, ←Mor.seq_push,pinch_incl (m.good I), Mor.seq_push]
    exact ((f I).push_mono (Lining.back ..)).trans h
  exact
    { width := rfl
      freq := rfl
      age _ := thru (m.tile I _ _ (r.le _))
      band _ := ⟨thru (m.tile I _ _ le_rfl),thru (m.tile I _ _ le_rfl)⟩
      pkt _ _ _ := thru (m.pkt ..).le }

variable [ETape.DepthAPI]

lemma Valid.peel (d : s.Valid) (p : Nat.Primes) (l : u ≤ w)
    (e : ι ↪ ℕ) {I} (r : Tax I) :
    (d.shed u e r).Peel (d.shed w e r) (s.grow p I l) (s.erase p I u w) where
  out := (d.up p l).shed d e r
  back := (d.down p l).shed d e r
  cancel := d.erase_grow p I l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
