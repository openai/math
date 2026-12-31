module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Batch

/-!
# Zipped replay on sides
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Pointwise

namespace Side

variable {S : Space} {k : ℕ}

abbrev pieces (i : Side S k) (n : ZIdx) := i.I ⊗ᵥ i.B n
abbrev Knob (k : ℕ) (n : ZIdx) := Fin (zCount n ^ k)

instance (k) (n) : Nonempty (Knob k n) := ⟨⟨0,pow_pos (zCount_pos n) k⟩⟩

structure Frames (S : Space) (k : ℕ) where
  F (i : Side S k) (n : ZIdx) : FrameSum S (Knob k n)
  good (i) : ∀ᶠ n in thinU.f, (F i n).Good i.I (fun _ => i.pieces n)
  supports (i) {s} (hr : i.r ⊆ s) (hi : Supports s i.I) :
    ∀ᶠ n in thinU.f, Supports s (F i n)
  payload (i) {x} (hx : i.I.Has x) (hd : Apart i.r x) :
    ∀ᶠ n in thinU.f, (i.pieces n).Has (i.I.cyl (i.B n) x) ∧
      (F i n).zip (fun _ => i.I.cyl (i.B n) x) = x
  carry (i j) (er : i.r = j.r) (eB : i.B = j.B)
    {a : Cut S} (ha : a.Rel i.I j.I) (hd : Apart i.r a) :
    ∀ᶠ n in thinU.f, (i.I.wk j.I a (i.B n)).Rel (i.pieces n) (j.pieces n) ∧
      (F i n).zipRel (F j n) (fun _ => i.I.wk j.I a (i.B n)) = a

variable [Zoom]

lemma zRep (i : Side S k) : i.up.ZRep i.pieces := i.foil.zRep.amp _

namespace Frames

variable (F : Frames S k)

omit [Zoom] in
lemma knob_scale (n : ZIdx) (x : ℝ) : ∑ _ : Knob k n, x = x / zMass n ^ k := by
  simp [Knob, zMass, mul_comm]

def sub (i : Side S k) : Batch S k where
  domain := i.pieces
  up := i.up
  down := i.I
  zRep := i.zRep
  stretch := fun n x => (F.F i n).zip (fun _ => x)
  valid := (F.good i).mono fun _ h _ _ => h.has_zip _
  scale := (F.good i).mono fun _ h _ _ hx hy => (h.gap_zip (fun _ => hx) (fun _ => hy)).trans
    (knob_scale _ _)

def rel (i j : Side S k) : Batch S k where
  domain := fun n => (i.pieces n).prod (j.pieces n)
  up := i.up.prod j.up
  down := i.I.prod j.I
  zRep := i.zRep.prod j.zRep
  stretch := fun n a => (F.F i n).zipRel (F.F j n) (fun _ => a)
  valid := ((F.good i).and (F.good j)).mono fun _ h _ _ => h.1.rel_zipRel h.2 _
  scale := ((F.good i).and (F.good j)).mono fun _ h _ _ hx hy =>
    (h.1.gap_zipRel h.2 (fun _ => hx) (fun _ => hy)).trans (knob_scale _ _)

abbrev Ok (p : Playback S) (i : Side S k) := p.eventual.PlaysI (fun _ => i.I) i.I

omit [Zoom] in
lemma ev_ok (P : PlayFilter S) (i : Side S k) : ∀ᶠ p in P.f, Ok p i :=
  (P.ev_constI _).mono fun _ h => h.eventual

noncomputable abbrev replay : Replay S k where
  ReSub p i := (F.sub i).Decode p
  ReRel p i j a b := (F.rel i j).Decode p a b ∧ Ok p i ∧ Ok p j
  le_iff := Batch.Decode.le_iff
  rel h := h.1.has
  rel' h := h.1.has' (h.2.1.prod h.2.2)
  eq_iff hx hy := hx.1.eq_iff hy.1
  lo {_ i _ _ _} h := Batch.of_fixed i.zRep.lo h.2.1.lo
    ((F.good i).mono fun _ f => ⟨(i.pieces _).has_lo, f.zip_lo⟩)
  hi {_ i _ _ _} h := Batch.of_fixed i.zRep.hi h.2.1.hi
    ((F.good i).mono fun _ f => ⟨(i.pieces _).has_hi, f.zip_hi⟩)
  image {_ i j _ _ _ _} ha hx := ha.1.transfer Cut.image hx Cut.ZRep.image Playback.Plays.image (by
    filter_upwards [F.good i,F.good j] with n hi hj a x ha hx
    exact ⟨Cut.Rel.has_image ha _, (hi.image_zipRel hj (fun _ => ha) (fun _ => hx)).symm⟩)
  rev {_ i j _ _} ha := ⟨ha.1.transfer (fun x _ => x.rev) ha.1 (fun h _ => h.rev) (fun h _ => h.rev)
    (.of_forall fun n a _ ha _ => ⟨Cut.Rel.rev ha,
      (FrameSum.rev_zipRel (F.F i n) (F.F j n) (fun _ => a)).symm⟩),ha.2.symm⟩
  seq {_ i j m _ _ _ _} ha hb := ⟨ha.1.transfer Cut.seq hb.1 Cut.ZRep.seq Playback.Plays.seq (by
    filter_upwards [F.good i,F.good j,F.good m] with n hi hj hm a b ha hb
    exact ⟨Cut.Rel.seq ha hb, (hi.seq_zipRel hj hm (fun _ => ha) (fun _ => hb)).symm⟩),ha.2.1,hb.2.2⟩
  ev_replay P i j _ ha := by
    filter_upwards [ev_ok P i,ev_ok P j,Batch.ev_decode (B := F.rel i j) P ha] with p hi hj h
    obtain ⟨_,h⟩ := h
    exact ⟨_,h,hi,hj⟩
  ev_payload P i {_} hx hd := (P.ev_const _).mono fun _ h =>
    Batch.of_fixed (i.foil.zRep.ampSub _ _) h.eventual (F.payload _ hx hd)
  ev_carry P i j er eB {a} ha hd := by
    filter_upwards [ev_ok P i,ev_ok P j,P.ev_const a] with p hi hj h
    exact ⟨Batch.of_fixed (i.foil.zRep.ampRel _ _ _) h.eventual (F.carry i j er eB ha hd),hi,hj⟩
  ev_replay_supported P i j {_} ha {_} hs hi hj hi' hj' hsa := by
    refine ((Batch.ev_supports (B := F.rel i j) P ha hs hsa ?_).and
      ((ev_ok P i).and (ev_ok P j))).mono ?_
    swap
    · rintro _ ⟨⟨_,h,hs⟩,ok⟩
      exact ⟨_,⟨h,ok⟩,hs⟩
    intro g hg
    filter_upwards [F.supports i hi hi', F.supports j hj hj'] with n fi fj a ha
    constructor
    · have hi := hi'.tensorI ((i.foil.supports n).mono hi)
      have hj := hj'.tensorI ((j.foil.supports n).mono hj)
      have e : g • (F.rel i j).domain n = (F.rel i j).domain n := (hi.prodI hj) g hg
      exact e ▸ Ivl.Has.smul g ha
    · change (F.F i n).zipRel _ _ = g • (F.F i n).zipRel _ _
      rw [FrameSum.smul_zipRel,fi g hg,fj g hg]

end Frames
end Side
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
