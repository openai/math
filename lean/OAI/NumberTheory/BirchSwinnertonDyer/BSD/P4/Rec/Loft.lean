module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Boost

/-! # Arithmetic vertical elimination -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

/-! ## Constructor for vertical elimination -/

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
variable {R : Stack C} {q : Reactor R}


/-- Vertical input at a fixed cutoff and compact disks. `inc` is β;
`dB` is the Betti differential; `X` is Γ. Frames are per lane to term,
except for the last two truncation frames which are just per term. -/
structure Loft (q : Reactor R) where
  start : ℝ
  base_le : R.base ≤ start
  B : Slots C
  P : Slots C
  X : ℝ → Slots C
  slot : Slots C
  seg : Layers (X start) P B
  legs : Layers P (R.slot start) slot
  dB (i : ℤ) : B.term i ⟶ B.term (i+1)
  dB_sq i : dB i ≫ dB (i+1) = 0
  inc (s : ℝ) (i : ℤ) : (X s).term i ⟶ B.term i
  seg_inc i : (seg.seat i).inl = inc start i
  F (s : ℝ) (i : ℤ) : (X s).term i ⟶ (R.slot s).term i
  step {s t} (hs : start ≤ s) (h : s ≤ t) i :
    ∃ u : (X s).term i ⟶ (X t).term i, u ≫ inc t i = inc s i ∧
      u ≫ F t i = F s i ≫ R.slide s t i
  chain {s} (hs : start ≤ s) i :
    ∃ t, s + R.gain ≤ t ∧ ∃ g : (X s).term i ⟶ (X t).term (i+1),
      g ≫ inc t _ = inc s i ≫ dB i ∧ g ≫ F t _ = F s i ≫ q.jump s t i
  more (s : ℝ) (i : ℤ) : C
  highX {s} (h : start ≤ s) (i : ℤ) :
    SumFrame ((X start).term i) (more s i) ((X s).term i)
  highR {s} (h : start ≤ s) (i : ℤ) :
    SumFrame ((R.slot start).term i) (more s i) ((R.slot s).term i)
  high_inc {s} (h : start ≤ s) i :
    (highX h i).inl ≫ inc s i = inc start i
  high_slide {s} (h : start ≤ s) i :
    (highR h i).inl = R.slide start s i
  high_lo {s} (h : start ≤ s) i :
    (highX h i).inl ≫ F s i = F start i ≫ R.slide start s i
  high_F {s} (h : start ≤ s) i :
    F s i ≫ (highR h i).snd = (highX h i).snd

namespace Loft

variable (L : Loft q)

def lift (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ (L.X s).term i :=
  if h : L.start ≤ s then (L.highR h i).snd ≫ (L.highX h i).inr else 0

lemma left_part {s} (h : L.start ≤ s) (i) :
    𝟙 _ - L.F s i ≫ L.lift s i =
    (L.highX h i).fst ≫ (L.highX h i).inl := by
  rw [lift, _root_.dite_eq_left h, ← assoc, high_F, sub_eq_iff_eq_add, SumFrame.total]

lemma right_part {s} (h : L.start ≤ s) (i) :
    ∃ v, 𝟙 _ - L.lift s i ≫ L.F s i = v ≫ R.slide L.start s i := by
  refine ⟨(𝟙 _ - L.lift s i ≫ L.F s i) ≫ (L.highR h i).fst, ?_⟩
  rw [← L.high_slide h]
  apply (L.highR h i).hom_ext
  · rw [assoc, assoc, SumFrame.inl_fst, comp_id]
  · simp [lift, h, L.high_F]

@[instance_reducible]
def vert : Vertical q where
  start := L.start
  base_le := L.base_le
  B := L.B.term
  P := L.P.term
  dB := L.dB
  dB_sq := L.dB_sq
  X s := (L.X s).term
  inc := L.inc
  F := L.F
  step := L.step
  chain := L.chain
  seg := L.seg.seat
  seg_inc := L.seg_inc
  slot := L.slot
  rep := L.legs.seat
  lift := L.lift
  lift_low s i := by
    unfold lift
    split
    · next h => rw [← L.high_slide h]; simp
    · rw [comp_zero]
  top_left h i := by
    refine ⟨(L.highX h i).fst, ?_⟩
    rw [L.left_part h, assoc, assoc, L.high_inc, L.high_lo]; exact ⟨rfl,rfl⟩
  top_right h i := by
    obtain ⟨_, e⟩ := L.right_part h i
    simp [e, R.slide_ret_assoc h]

/-- Expansion in terms of lane-wise sum legs. Used for estimates as well as
definitional equality hygiene. -/
lemma qB (i : ℤ) :
    L.vert.qB i =
    (L.seg.seat i).snd ≫ (L.legs.seat i).inl -
      (L.seg.seat i).fst ≫ L.F L.start i ≫ (L.legs.seat i).inr := rfl

lemma qR (s : ℝ) (i : ℤ) :
    L.vert.qR s i =
    (𝟙 _ - L.lift s i ≫ L.F s i) ≫ R.slide s L.start i ≫ (L.legs.seat i).inr -
      L.lift s i ≫ L.inc s i ≫ L.vert.qB i := rfl

lemma port_d (i : ℤ) :
    (L.legs.seat i).inl ≫ L.vert.d i ≫ (L.legs.seat (i+1)).fst =
      (L.seg.seat i).inr ≫ L.dB i ≫ (L.seg.seat (i+1)).snd :=
  L.vert.port_d i

lemma dev_port (i : ℤ) :
    (L.legs.seat i).inl ≫ (L.vert.d i - L.slot.d0 i) =
    (L.seg.seat i).inr ≫ (L.dB i - L.B.d0 i) ≫ L.vert.qB _ := by
  have hs (j) : (L.seg.seat j).inr ≫ L.vert.qB j = (L.legs.seat j).inl :=
    L.vert.inr_qB j
  rw [comp_sub, sub_comp, comp_sub, L.legs.d0_inl, L.seg.d0_inr_assoc,
    hs, ← hs i, assoc, L.vert.qB_d]
  rfl

lemma dev_R {t} (h : L.start + R.gain ≤ t) (i : ℤ) :
    (L.legs.seat i).inr ≫ (L.vert.d i - L.slot.d0 i) =
    R.slide L.start t i ≫ (q.d t i - (R.slot t).d0 i) ≫ L.vert.qR t _ := by
  have e (j) : L.vert.qR L.start j = (L.legs.seat j).inr := L.vert.qR_start j
  have ht := (le_add_of_nonneg_right R.gain_nonneg).trans h
  rw [comp_sub, sub_comp, comp_sub, L.legs.d0_inr, R.slide_d0_assoc,
    L.vert.slide_qR ht, e, ← e i, L.vert.qR_d_at L.base_le h, Reactor.jump, assoc]

lemma dev {t} (h : L.start + R.gain ≤ t) (i : ℤ) :
    L.vert.d i - L.slot.d0 i =
    (L.legs.seat i).bin.desc
      ((L.seg.seat i).inr ≫ (L.dB i - L.B.d0 i) ≫ L.vert.qB _)
      (R.slide L.start t i ≫ (q.d t i - (R.slot t).d0 i) ≫ L.vert.qR t _) := by
  apply (L.legs.seat i).hom_ext'
  · rw [SumFrame.inl_desc, dev_port]
  · rw [SumFrame.inr_desc, L.dev_R h]

end Loft
end BSD.P4.Rec

/-! ## Vertical estimates -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


variable [T.Law] [T.RankComplete]
variable {R : Stack (RCat T r)} {q : Reactor R}

/-- Estimates needed for vertical elimination. -/
structure Annotated (q : Reactor R) : Prop where
  slot (s) : EasySlots (R.slot s)
  int (s) : IntSlots (R.slot s)
  sunny (s) : SunnySlots (R.slot s)
  move (s t) : ChargedLo 0 (R.move s t)
  dev (s) : ChargedLo 1 (fun i => q.d s i - (R.slot s).d0 i)

namespace Loft

/-- Estimates and concentration. -/
structure Outlay (L : Loft q) : Prop where
  reactor : Annotated q
  X (s) : Weft (L.X s)
  B : Weft L.B
  P : Weft L.P
  slot : Weft L.slot
  seg : EasyFrame L.seg.lane
  legs : EasyFrame L.legs.lane
  highX {s} (h : L.start ≤ s) : EasyFrame (L.highX h)
  highR {s} (h : L.start ≤ s) : EasyFrame (L.highR h)
  devB : ChargedLo 1 (fun i => L.dB i - L.B.d0 i)
  inc (s) : ChargedLo 0 (L.inc s)
  F (s) : ChargedLo 0 (L.F s)
  sunnyP : SunnySlots L.P
  sunny : SunnySlots L.slot
  row (n) : RowFrame (L.legs.lane n)
  int_seg (n) : IntFrame (L.seg.lane n)
  int_dB (i) : Whole (L.dB i)
  int_inc (s i) : Whole (L.inc s i)
  lowB {n} : n ≤ 0 → IsZero (L.B.lane n)

namespace Outlay

variable {L : Loft q} (h : L.Outlay)
include h

lemma lowP {n} (e : n ≤ 0) : IsZero (L.P.lane n) := by
  rw [IsZero.iff_id_eq_zero, ← (L.seg.lane n).inr_snd,
    (h.lowB e).eq_of_tgt (L.seg.lane n).inr 0, zero_comp]

lemma pad : L.vert.d 0 = 0 :=
  L.vert.pad ((L.B.term_zero 0 (h.lowB (by decide)) (h.lowB le_rfl)).eq_of_src ..)

lemma int_legs (n) : IntFrame (L.legs.lane n) :=
  (h.row n).int (h.P.int.lane n) ((h.reactor.int _).lane n) (h.slot.int.lane n)

variable [T.integral.RankComplete]

lemma seg_term : EasyFrame L.seg.seat :=
  (h.X _).easy.seat h.P.easy h.B.easy _ h.seg

lemma legs_term : EasyFrame L.legs.seat :=
  h.P.easy.seat (h.reactor.slot _) h.slot.easy _ h.legs

lemma int_seg_term (i) : IntFrame (L.seg.seat i) :=
  (h.X _).int.seat h.P.int h.B.int _ h.int_seg i

lemma int_legs_term (i) : IntFrame (L.legs.seat i) :=
  h.P.int.seat (h.reactor.int _) h.slot.int _ h.int_legs i

lemma port (i) :
    Whole ((L.legs.seat i).inl ≫ L.vert.d i ≫ (L.legs.seat (i+1)).fst) := by
  rw [L.port_d]
  exact (h.int_seg_term _).winr.comp ((h.int_dB i).comp (h.int_seg_term _).wsnd)

lemma slide (s t) : ChargedLo 0 (R.slide s t) :=
  (h.reactor.slot s).dia (h.reactor.slot t) (h.reactor.move s t)

lemma qB : ChargedLo 0 L.vert.qB := by
  rw [funext L.qB]
  exact (h.seg_term.snd.then0 h.legs_term.inl).sub
    (h.seg_term.fst.then0 ((h.F _).then0 h.legs_term.inr))

lemma lift (s) : ChargedLo 0 (L.lift s) := by
  by_cases e : L.start ≤ s
  · exact ((h.highR e).snd.then0 (h.highX e).inr).congr fun i => by
      rw [Loft.lift, _root_.dite_eq_left e]
  · exact (ChargeAt.zero (h.reactor.slot s).term (h.X s).easy.term).congr fun i => by
      rw [Loft.lift, _root_.dite_eq_right e]

lemma qR (s) : ChargedLo 0 (L.vert.qR s) := by
  rw [funext (L.qR s)]
  exact (((ChargeAt.id (h.reactor.slot s).term).sub ((h.lift s).then0 (h.F s))).then0
    ((h.slide ..).then0 h.legs_term.inr)).sub
      ((h.lift s).then0 ((h.inc s).then0 h.qB))

lemma dev : ChargedLo 1 (fun i => L.vert.d i - L.slot.d0 i) := by
  simp_rw [L.dev le_rfl]
  exact h.legs_term.desc
    (h.seg_term.inr.start0 (h.devB.then0 (h.qB.plus 1)))
    ((h.slide ..).start0 ((h.reactor.dev _).then0 ((h.qR _).plus 1)))

lemma d : ChargedLo 0 L.vert.d :=
  ((h.dev.weaken zero_le_one).add h.slot.easy.d0).congr fun _ => sub_add_cancel _ _

end Outlay
end Loft

end BSD.P4.Rec

/-! ## Core estimates -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


variable [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap]
variable (r) {s : Slots C} {R : Stack C}

lemma Whole.core {x y : C} {f : x ⟶ y}
    (hx : IntObj x) (hy : IntObj y) (p : IntMap f) :
    Whole ((RCat.core T r).map f) :=
  ⟨fun _ => hx, fun _ => hy, fun _ _ => p⟩

namespace Slots.CoreLaw

variable (h : s.CoreLaw T)
include h

lemma int : IntSlots (s.image (RCat.core T r)) where
  sum _ :=
    .mk'
      (Whole.core r (h.term.2 _) (h.lane.2 _) (h.fst.2 _))
      (Whole.core r (h.term.2 _) (h.lane.2 _) (h.snd.2 _))
      (Whole.core r (h.lane.2 _) (h.term.2 _) (h.inl.2 _))
      (Whole.core r (h.lane.2 _) (h.term.2 _) (h.inr.2 _))

lemma easy : EasySlots (s.image (RCat.core T r)) := by
  have hl : T.integral.GoodObj intParam (fun i => s.lane (i-1)) :=
    (h.lane.reindex _).mono (poly_minus 1)
  exact ⟨{
    fst := ChargeAt.core_i h.term hl h.fst
    snd := ChargeAt.core_i h.term h.lane h.snd
    inl := ChargeAt.core_i hl h.term h.inl
    inr := ChargeAt.core_i h.lane h.term h.inr
  }⟩

end Slots.CoreLaw

lemma Stack.CoreLaw.charged (h : R.CoreLaw T) (a s t : ℝ) :
    ChargedLo a ((R.image (RCat.core T r)).move s t) :=
  ChargeAt.core (h.slot s).lane (h.slot t).lane (h.move ..)

variable {r} [T.integral.RankComplete]

lemma Annotated.of_core {q : Reactor (R.image (RCat.core T r))}
    (h : R.CoreLaw T) (d : ∀ s, ChargedLo 0 (q.d s)) :
    Annotated q where
  slot s := (h.slot s).easy r
  int s := (h.slot s).int r
  sunny _ := ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  move := h.charged r 0
  dev s := ((d s).sub ((h.slot s).easy r).d0).hurry 1 fun _ => .inl fun _ => le_rfl

omit [T.AllObj] [T.AllMap] in
lemma Annotated.d {R' : Stack (RCat T r)} {q : Reactor R'} (h : Annotated q)
    (s : ℝ) : ChargedLo 0 (q.d s) :=
  (((h.dev s).weaken zero_le_one).add (h.slot s).d0).congr fun _ => sub_add_cancel _ _

lemma potent_of_core {q : Reactor (R.image (RCat.core T r))}
    (h : R.CoreLaw T) (d : Annotated q) (z : ∀ s, (q.zeta s).Potent) :
    q.Potent where
  stack := h.potent r
  d s i := (d.d s).potent i
  zeta := z

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
