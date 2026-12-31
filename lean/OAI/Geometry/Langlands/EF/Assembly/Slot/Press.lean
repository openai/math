module

public import OAI.Geometry.Langlands.EF.Assembly.Slot.API
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Geometry.Langlands.EF.Assembly.Slot.Stack
import OAI.Geometry.Langlands.EF.DSLClosure
import OAI.Geometry.Langlands.EF.TCGrid.Transport

/-!
# Slot metering: basic columns
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

structure Meter (s : Scale) (j : ℕ) : Prop where
  h : Specs s
  jlt : j < classes s

def Meter.g {s j} (m : Meter s j) : TCGrid where
  w := s.n^6
  N := 16 * cap s j
  fits := m.h.fits ⟨j,m.jlt⟩
  large := m.h.thousand

namespace Meter
open TCGrid Hand

variable {s : Scale} {j : ℕ} (m : Meter s j)
include m

local notation "X" => Hand s j
local notation "Y" => (@id X)
local notation "C" => m.g.Col Y

lemma pulse : slab s ≤ cap s j := m.h.span ⟨_,m.jlt⟩
lemma capN : cap s j ≤ m.g.N := Nat.le_mul_of_pos_left _ (by decide : 0 < 16)
lemma one : Nat.card Unit ≤ m.g.N :=
  (Nat.card_unique).trans_le ((m.h.pos.trans_le m.pulse).trans_le m.capN)

lemma room : s.P * ports s ≤ m.g.N :=
  (m.h.line ⟨_,m.jlt⟩).trans m.capN

lemma pairs : Nat.card (Pairing s) ≤ m.g.N := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card,card_row,Nat.card_fin]; exact m.room

lemma rows : Nat.card (Row s) ≤ m.g.N := by
  rw [Nat.card_eq_fintype_card,card_row]
  exact (Nat.le_mul_of_pos_right _ m.h.ink).trans m.room

lemma port : Nat.card (Port s) ≤ m.g.N := by
  rw [Nat.card_fin]; exact (Nat.le_mul_of_pos_left _ m.h.rows).trans m.room

lemma small : 2^(s.n^5) ≤ 2^m.g.w := Nat.pow_le_pow_right (by decide) m.h.width'
lemma short : s.f < 2^m.g.w := (m.h.short.trans_lt m.h.lens).trans_le m.small
lemma bits5 : s.n^5 < 2^m.g.w := m.h.width'.trans_lt Nat.lt_two_pow_self

variable {ι : Type} [Finite ι]

lemma const (c : Nat.card ι ≤ m.g.N) {a} (h : a < 2^m.g.w) :
    C 1 (fun _ (_ : ι) => a) :=
  m.g.col_const _ _ c (fun _ => h)

lemma rankC : C 1 (fun _ => @rank s) := m.g.col_const _ _ m.rows
  (fun r => ((rank_lt r).trans m.h.pmark).trans_le m.small)

lemma portC : C 1 (fun _ (i : Port s) => i.val) := m.g.col_const _ _ m.port
  (fun i => (i.isLt.trans m.h.imark).trans_le m.small)

lemma rankP : C 1 (fun _ (p : Pairing s) => rank p.1) :=
  m.rankC.reindex Prod.fst m.pairs

lemma portP : C 1 (fun _ (p : Pairing s) => p.2.val) :=
  m.portC.reindex Prod.snd m.pairs

lemma fields : m.g.Has Y 0 (fun x => x.1.2.2) :=
  (m.g.has_id Y).rewire (.comp .snd (.comp .snd .fst))

lemma pktBit : C 1 (fun x i => (x.1.2.2 i).1.toNat) :=
  (m.fields.array .fst).bool m.port

abbrev weight (x : X) (i) := (x.1.2.2 i).2.1.toNat

lemma weightC : C 1 weight :=
  (m.fields.array (.comp .fst .snd)).toNat m.port (by rw [Nat.zero_add,Nat.mul_one]; exact m.h.width')

lemma modeC (idx : ι → Port s) (f : X → ι → Mode → ℕ)
    {a b c} (e : C a (fun x i => f x i .empty))
    (p : C b (fun x i => f x i .packet))
    (t : C c (fun x i => f x i (.edge (weight x (idx i))))) :
    C (a+b+c+4) (fun x i => f x i (x.mode (idx i))) := by
  have z := Col.zero _ Y e.card
  refine (((m.pktBit.reindex idx e.card).iteEq z
    ((m.weightC.reindex idx e.card).iteEq z e t) p).mono (by omega)).congr ?_
  intro x i
  rw [mode, Meta.mode]
  cases (x.1.2.2 (idx i)).1 <;> simp only [weight, Bool.toNat_false, Bool.toNat_true,
    Bool.false_eq_true, ite_false, ite_true, Nat.one_ne_zero]
  split <;> rfl

lemma needC : C 7 (fun x i => need s (weight x i)) :=
  ((m.weightC.add (m.const m.port m.h.frontfit)).div (m.const m.port m.h.qfit)).add
    (m.g.ones_col _ m.port)

lemma usedC : C 12 (fun x i => used s (x.mode i)) :=
  m.modeC id (fun _ _ => used s) (Col.zero _ _ m.port)
    (m.const m.port ((Nat.div_le_self ..).trans_lt m.h.packet)) m.needC

lemma indexC : C 17 index :=
  (m.portC.sumLT m.portC m.usedC).mul (m.const m.port m.h.qfit)

lemma offsetC : C 15 (fun x (_ : Unit) => x.offset) :=
  let t := (Col.zero _ _ m.one).sumEq (Col.zero _ _ m.port) m.usedC
  (t.congr (fun _ _ => finsum_congr fun _ => ite_eq_left rfl)).mul (m.const m.one m.h.qfit)

abbrev Atom (s : Scale) (j : ℕ) := Fin (size s j * s.Q)

lemma spanN : size s j * s.Q ≤ m.g.N :=
  (Nat.div_mul_le_self ..).trans m.capN

lemma bookC : C 1 (fun _ (i : Atom s j) => i.val) :=
  m.g.col_const _ _ ((Nat.card_fin _).trans_le m.spanN)
    (fun i => (i.isLt.trans_le m.spanN).trans m.g.fits)

lemma tapeC : C 1 (fun x (i : Atom s j) => (tape x.2 i.val).toNat) := by
  apply Has.bool _ m.bookC.card
  apply (m.g.has_id Y).rewire (j := fun x (i : Atom s j) => tape x.2 i.val)
  apply Rewire.pi
  intro i
  simp only [tape,dite_eq_left i.isLt]
  exact (Rewire.eval _).comp ((Rewire.eval _).comp .snd)

lemma atC {f : X → ι → ℕ} {a} (b : C a f) :
    C (a+3) (fun x i => (tape x.2 (f x i)).toNat) := by
  refine (b.sumEq m.bookC m.tapeC).congr ?_
  intro x i
  by_cases h : f x i < size s j * s.Q
  · exact finsum_hit _ (i := ⟨_,h⟩) (fun _ => Fin.ext_iff.symm)
  · have n (v : Atom s j) : v.val ≠ f x i := by omega
    rw [show tape x.2 (f x i) = false from dite_eq_right h]
    simp [n]

abbrev EdgeBit (s : Scale) := Pairing s × Fin (s.n^5)
lemma edges : Nat.card (EdgeBit s) ≤ m.g.N := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card,card_row]
  exact (m.h.headers ⟨_,m.jlt⟩).trans m.capN

lemma headBits : C 26 (fun x (i : EdgeBit s) =>
    (bits (Letters.head (x.reel i.1.2) i.1.1) i.2).toNat) := by
  have idx := m.indexC.reindex (fun i => i.1.2) m.edges
  have r := m.rankP.reindex Prod.fst m.edges
  have b := m.g.col_const Y (fun i => i.2.val) m.edges
    (fun i => i.2.isLt.trans m.bits5)
  refine (m.atC (idx.add ((r.mul (m.const m.edges m.bits5)).add b))).congr ?_
  intro x i
  rw [Letters.head_bits,blocks_val]; rfl

lemma extentC : C 27 (fun x (p : Pairing s) => Letters.extent (x.reel p.2) p.1) :=
  have b : m.g.Has Y 26 (fun x (p : Pairing s) => Letters.head (x.reel p.2) p.1) :=
    Has.of_field_bits m.headBits
  b.toNat m.pairs (m.h.width'.trans (Nat.le_mul_of_pos_right _ (by decide)))

lemma rawLenC : C 32 rawLen :=
  m.modeC Prod.snd (fun x p y => y.len (x.reel p.2) p.1)
    (Col.zero _ _ m.pairs) (m.const m.pairs m.short) m.extentC

lemma lineC : C 34 (fun x (p : Pairing s) => Letters.line (x.reel p.2) p.1) := by
  refine (m.const m.pairs m.h.frontfit).add
    ((m.portP.sumEqLT m.rankP m.portP m.rankP m.extentC).congr ?_)
  intro x p
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp [← Fin.ext_iff, ite_and,start,finsum_eq_sum_of_fintype]

lemma rawAdrC : C 59 rawAdr :=
  (m.indexC.reindex Prod.snd m.pairs).add
    (m.modeC Prod.snd (fun x p y => y.address (x.reel p.2) p.1)
      (Col.zero _ _ m.pairs) (m.rankP.mul (m.const m.pairs m.short)) m.lineC)

/-! Applying masks. -/

abbrev Pin (s : Scale) := Pairing s × Fin (s.n^4)

lemma pins : Nat.card (Pin s) ≤ m.g.N := by
  refine le_trans ?_ m.edges
  rw [Nat.card_prod,Nat.card_prod (Pairing s) (Fin (s.n^5)),Nat.card_fin,Nat.card_fin]
  exact Nat.mul_le_mul_left _ m.h.width

lemma maskBit : C 1 (fun x (i : Pin s) =>
    (bits (x.1.2.mask i.1.2 i.2) ()).toNat) := by
  apply Has.bool _ m.pins
  exact m.fields.rewire (j := fun y (i : Pin s) => bits ((y i.1.2).2.2 i.2) ())
    (.pi fun i _ => .inl ⟨⟨i.1.2,Sum.inr (Sum.inr ⟨i.2,()⟩)⟩,rfl⟩)

omit m in
private lemma plus (a b : ZMod 2) :
    (if (bits a ()).toNat = (bits b ()).toNat then 0 else 1) = (bits (a+b) ()).toNat := by
  revert a b; decide

lemma sourceBits : C 4 (fun x (i : Pin s) =>
    (bits (rowword (x.source i.1).1) i.2).toNat) := by
  have u : 1 < 2^m.g.w := Nat.one_lt_two_pow (by have := m.g.large; omega)
  have a := m.g.col_const Y (fun i => (bits (i.1.1 i.2) ()).toNat) m.pins
    (fun _ => (Bool.toNat_le _).trans_lt u)
  refine (a.iteEq m.maskBit (Col.zero _ _ m.pins) (m.g.ones_col _ m.pins)).congr ?_
  intro x i
  rw [rowword, Equiv.apply_symm_apply]; exact plus ..

lemma sourceC : C 5 (fun x p => rank (x.source p).1) :=
  have b : m.g.Has Y 4 (fun x p => rowword (x.source p).1) :=
    Has.of_field_bits m.sourceBits
  b.toNat m.pairs ((m.h.width.trans m.h.width').trans (Nat.le_mul_of_pos_right _ (by decide)))

lemma liftC {f : X → Pairing s → ℕ} {a} (b : C a f) :
    C (60+a+1) (fun x p => f x (x.source p)) := by
  apply ((m.sourceC.pair m.portP).sumEq (m.rankP.pair m.portP) b).congr
  intro x p
  refine finsum_hit _ (fun z => ?_)
  rw [Nat.pair_eq_pair]
  exact ⟨fun ⟨r,i⟩ => Prod.ext (rank_inj r) (Fin.ext i), by rintro rfl; exact ⟨rfl,rfl⟩⟩

lemma lenC : C 93 len := m.liftC m.rawLenC
lemma adrC : C 120 adr := m.liftC m.rawAdrC

end Meter
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Local acceptability meter
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

namespace Meter
open TCGrid Hand

variable {s : Scale} {j : ℕ} (m : Meter s j)
include m

local notation "X" => Hand s j
local notation "Y" => (@id X)
local notation "C" => m.g.Col Y

def mass (x : X) (n : ℕ) :=
  ∑ᶠ b : Atom s j, if b.val < n then (tape x.2 b.val).toNat else 0

def tone (x : X) (a b : ℕ) := mass x b - mass x (min a b)

omit m in
lemma splitSum {ι : Type} [Finite ι] (v : ι → ℕ)
    (p q r : ι → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ i, (p i ↔ q i ∨ r i) ∧ ¬(q i ∧ r i)) :
    (∑ᶠ i, if p i then v i else 0) - (∑ᶠ i, if q i then v i else 0) =
      ∑ᶠ i, if r i then v i else 0 := by
  apply Nat.sub_eq_of_eq_add
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  specialize h i
  split_ifs <;> grind

omit m in
private lemma zero_sum {ι : Type} [Finite ι] (v : ι → ℕ) :
    (∑ᶠ i, v i) = 0 ↔ ∀ i, v i = 0 := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

omit m in
lemma tone_zero (x : X) (a b) :
    tone x a b = 0 ↔ ∀ k, a ≤ k → k < b → tape x.2 k = false := by
  rw [tone,mass,mass,splitSum _ (fun i : Atom s j => i.val < b)
    (fun i => i.val < min a b) (r := fun i => a ≤ i.val ∧ i.val < b) (h := by intro i; omega),
    zero_sum]
  constructor
  · intro e k ka kb
    by_cases h : k < size s j * s.Q
    · simpa [ka,kb] using e ⟨k,h⟩
    · rw [tape,dite_eq_right h]
  · intro e i
    split
    · rename_i h; simp [e i.val h.1 h.2]
    · rfl

lemma massC {ι : Type} [Finite ι] {y : X → ι → ℕ} {a} (c : C a y) :
    C (a+3) (fun x i => mass x (y x i)) :=
  c.sumLT m.bookC m.tapeC

def rest (x : X) := tone x x.offset (size s j * s.Q)

omit m in
lemma rest_ok (x : X) : rest x = 0 ↔ ∀ k ≥ x.offset, tape x.2 k = false := by
  rw [rest,tone_zero]
  constructor
  · intro e k h
    by_cases l : k < size s j * s.Q
    · exact e k h l
    · rw [tape,dite_eq_right l]
  · exact fun e k h _ => e k h

lemma restC : C 25 (fun x (_ : Unit) => rest x) :=
  have b := m.const m.one (m.spanN.trans_lt m.g.fits)
  (m.massC b).sub (m.massC (m.offsetC.min b))

def blank (x : X) (i : Port s) (w : ℕ) :=
  tone x (x.index i + (Letters.front s + w)) (x.index i + need s w * s.Q)

omit m in
lemma blank_ok (x : X) (i w) : blank x i w = 0 ↔
    ∀ k, Letters.front s + w ≤ k → k < need s w * s.Q → x.reel i k = false := by
  rw [blank,tone_zero]
  constructor
  · intro e k l u
    exact e (x.index i + k) (by omega) (by omega)
  · intro e k l u
    have := e (k - x.index i) (by omega) (by omega)
    rwa [reel, Nat.add_sub_of_le (by omega)] at this

lemma blankC : C 100 (fun x i => blank x i (weight x i)) :=
  have a := m.indexC.add ((m.const m.port m.h.frontfit).add m.weightC)
  have b := m.indexC.add (m.needC.mul (m.const m.port m.h.qfit))
  ((m.massC b).sub (m.massC (a.min b))).mono (by decide)

def volume (x : X) (i : Port s) :=
  ∑ᶠ r : Row s, Letters.extent (x.reel i) r

def excess (x : X) (i : Port s) :=
  ∑ᶠ r : Row s, (Letters.extent (x.reel i) r - s.b^80)

def score (x : X) (i : Port s) : Mode → ℕ
  | .empty | .packet => 0
  | .edge w => excess x i + (if volume x i = w then 0 else 1) + blank x i w

omit m in
lemma score_zero (x : X) (i y) :
    score x i y = 0 ↔ y.Good s (x.reel i) := by
  cases y <;> try exact iff_of_true rfl trivial
  rw [score,Nat.add_eq_zero_iff,Nat.add_eq_zero_iff,blank_ok,excess,zero_sum]

  simp only [Nat.sub_eq_zero_iff_le, ite_eq_left_iff, Nat.succ_ne_zero, imp_false, not_not]
  exact ⟨fun ⟨⟨a,v⟩,b⟩ => ⟨a,v,b⟩, fun ⟨a,v,b⟩ => ⟨⟨a,v⟩,b⟩⟩

lemma colSum {f : X → Pairing s → ℕ} {a} (z : C a f) :
    C (2+a+1) (fun x i => ∑ᶠ r, f x (r,i)) := by
  apply (m.portC.sumEq m.portP z).congr
  intro x i
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  simp [← Fin.ext_iff]

lemma scoreC : C 180 (fun x i => score x i (x.mode i)) :=
  have b := m.const m.pairs (m.h.lens.trans_le m.small)
  have a : C 32 excess := m.colSum (m.extentC.sub b)
  have v : C 30 volume := m.colSum m.extentC
  have z := Col.zero _ Y m.port
  have p := a.add (v.iteEq m.weightC z (m.g.ones_col _ m.port))
  (m.modeC id score z z (p.add m.blankC)).mono (by decide)

def total (x : X) := (∑ᶠ i, score x i (x.mode i)) + rest x

omit m in
lemma total_zero (x : X) : total x = 0 ↔ x.Ok := by
  rw [total, Nat.add_eq_zero_iff,rest_ok,zero_sum]
  simp_rw [score_zero]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨a,b⟩⟩

lemma totalC : C 207 (fun x (_ : Unit) => total x) :=
  ((Col.sumEq (Col.zero _ _ m.one) (Col.zero _ _ m.port) m.scoreC).congr
    (fun _ _ => finsum_congr fun _ => ite_eq_left rfl)).add m.restC

open Classical in
lemma sealOk : m.g.Has Y 209 (fun x => decide x.Ok) := by
  suffices t : m.g.Has Y 209 (fun x (_ : Unit) => decide x.Ok) from t.rewire (.eval ())
  apply Has.of_bool
  have z := Col.zero _ Y m.one
  refine (m.totalC.iteEq z (m.g.ones_col _ m.one) z).congr ?_
  intro x _
  by_cases h : x.Ok <;> simp [total_zero,h]

end Meter
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Metering dictionary bundle construction
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

namespace Meter
open TCGrid Hand

variable {s : Scale} {j : ℕ} (m : Meter s j)
include m

local notation "X" => Hand s j
local notation "Y" => (@id X)
local notation "C" => m.g.Col Y

lemma place : rounds s j * slab s ≤ 3 * cap s j := by
  rw [rounds, add_mul, one_mul]
  have := Nat.div_mul_le_self (2*cap s j) (slab s)
  have := m.pulse
  omega

lemma posN : Nat.card (Position s j) ≤ m.g.N := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,mul_left_comm]
  change _ ≤ 16 * _
  have := m.place; omega

lemma qC : C 1 (fun _ (u : Position s j) => u.1.val) := by
  refine m.g.col_const _ _ m.posN (fun u => u.1.isLt.trans ?_)
  refine lt_of_le_of_lt ?_ m.g.fits
  change _ ≤ 16 * _
  exact (Nat.le_mul_of_pos_right _ m.h.pos).trans
    (m.place.trans (Nat.mul_le_mul_right _ (by decide)))

lemma locC : C 1 (fun _ => @indexOf s j) := by
  refine m.g.col_const _ _ m.posN (fun u => lt_of_le_of_lt ?_ m.g.fits)
  change _ ≤ 16 * _
  have := (Nat.mul_le_mul_right (slab s) u.1.isLt.le).trans m.place
  have := m.pulse
  rw [indexOf]; omega

lemma countC : C 95 (fun x p => x.len p + 1) :=
  m.lenC.add (m.g.ones_col _ m.pairs)

lemma lengthC : C 98 length := by
  apply (m.rankC.sumEq m.rankP m.countC).congr
  intro x r
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]
  simp [rank_inj.eq_iff, length,finsum_eq_sum_of_fintype]

lemma headC : C 101 head := m.rankC.sumLT m.rankC m.lengthC

lemma bucketC : C 103 (fun x (p : Pairing s) => x.bucket p.1) :=
  (m.headC.reindex Prod.fst m.pairs).div
    (m.const m.pairs ((m.pulse.trans m.capN).trans_lt m.g.fits))

lemma lowC : C 202 low := by
  refine (m.headC.reindex Prod.fst m.pairs).add
    ((m.rankP.sumEqLT m.portP m.rankP m.portP m.countC).congr ?_)
  intro x p
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]
  simp [rank_inj.eq_iff, ite_and,start,finsum_eq_sum_of_fintype]

lemma highC : C 298 high := m.lowC.add m.countC

lemma selectC {f : X → Pairing s → ℕ} {a} (z : C a f) :
    C (2*a+720) (fun x => x.select (f x)) := by
  have lo := m.locC.add (m.g.ones_col _ m.posN)
  have r := (m.qC.sumEqLT lo m.bucketC m.lowC z).sub
    (m.qC.sumEqLT lo m.bucketC m.highC z)
  refine (r.mono (by omega)).congr ?_
  intro x u
  unfold select
  classical
  apply splitSum
  intro p
  simp only [Here,high]
  omega

lemma innerC : C 1126 inner := m.locC.sub (m.selectC m.lowC)

lemma bitC : C 2090 (fun x u =>
    (tape x.2 (x.select x.adr u + x.inner u)).toNat) :=
  m.atC ((m.selectC m.adrC).add m.innerC)

lemma stampCost : m.g.Has Y 4664 stamp := by
  have a := m.selectC (m.rankP.add (m.g.ones_col _ m.pairs))
  have b := m.selectC m.portP
  have d := Has.of_bool (f := fun (x : X) u => tape x.2 (x.select x.adr u + x.inner u)) m.bitC
  have z := (a.toBitVec (s.n^5)).zip ((b.toBitVec (s.n^5)).zip
    ((m.innerC.toBitVec (s.n^5)).zip d))
  exact z

lemma noteCost : m.g.Has Y (10^10) note := by
  have x := m.g.has_id Y
  have p := (x.rewire (.comp .fst .fst)).pair m.sealOk
  have r := x.rewire (.comp .fst (.comp .snd .fst))
  have z := ((p.pair (r.pair m.stampCost)).rewire
    (j := fun y q => (y.1,y.2.1,fun k => y.2.2 (q,k)))
    (by
      rintro ⟨q,i|i|⟨k,i⟩⟩
      · exact .inl ⟨.inl i,rfl⟩
      · exact .inl ⟨.inr (.inl i),rfl⟩
      · exact .inl ⟨.inr (.inr ⟨(q,k),i⟩),rfl⟩)).mono (l := 10^10) (by decide)
  exact z

lemma cost : TC (cap s j * s.n^200) (@note s j) := by
  refine m.noteCost.tc.mono ?_
  change 16 * cap s j * _ ≤ _
  rw [mul_comm 16, mul_assoc]
  exact Nat.mul_le_mul_left _ m.h.fuel

end Meter

public theorem localClaim : LocalClaim := by
  intro s h
  exact ⟨⟨h.codec, fun _ => Hand.note, fun j => Meter.cost ⟨h,j.isLt⟩,
    Note.response, Note.small, fun j a ha d file =>
    ((a.hand file).answers h j.isLt (a.offset_le file ha) d).trans
      (a.eval_eq file h d).symm⟩⟩

end OAI.Geometry.Langlands.EF.Assembly.Slot
