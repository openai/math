module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Pre
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Smooth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book} {v : Option P.K.V}

namespace Book

/-- Generators for averaging warm-ups. -/
abbrev Gen (B : P.Book) (v : Option P.K.V) := ↥(B.atoms v)

theorem gen_card (B : P.Book) (v : Option P.K.V) : Fintype.card (B.Gen v) ≤ P.s.M^3 :=
  (Fintype.card_coe _).trans_le (B.atoms_card v)

/-- Juxtaposition presenting a bag. -/
def scene (b : Multiset (B.Gen v)) : P.Question v :=
  Block.pi fun i => ((SlotList.ofBag b).slot i).val

/-- Juxtaposition class (additive). -/
def pile : Multiset (B.Gen v) →+ Pile P.C.tokens.Sym (P.K.ports v) where
  toFun b := (b.map fun a => a.val.pile).sum
  map_zero' := by simp
  map_add' := by simp

theorem scene_pile (b : Multiset (B.Gen v)) :
    (scene b).pile = pile b := by
  rw [scene,Block.pi_pile]
  exact ((SlotList.ofBag b).total_bag (·.val.pile)).trans
    (congrArg pile (SlotList.bag_ofBag b))

@[simp] theorem pile_singleton (a : B.Gen v) : pile {a} = a.val.pile := by simp [pile]

theorem pile_bag (l : SlotList (B.Gen v)) :
    pile l.bag = (Block.pi fun i => (l.slot i).val).pile := by
  rw [Block.pi_pile]; exact (l.total_bag (·.val.pile)).symm

theorem scene_fits (b : Multiset (B.Gen v)) :
    B.Fits (scene b).slots :=
  B.pi_fits fun _ => Subtype.property _

theorem scene_size (b : Multiset (B.Gen v)) :
    (scene b).slots.size ≤ b.card * P.s.M^5 := by
  let l := SlotList.ofBag b
  have e : b.card = Fintype.card l.I :=
    (congrArg Multiset.card (SlotList.bag_ofBag b)).symm.trans l.card_bag
  rw [e]; exact B.pi_size fun _ => Subtype.property _

end Book

namespace Seal

variable (s : Seal W B) (x : State W)

/-- Wallet price after masking, without warm-up. -/
def raw (A : P.Question v) := x.w.q.cost v (A.map s.mask.play)

/-- Background block from a bag. -/
def heat (b : Multiset (B.Gen v)) := (Book.scene b).map s.mask.play

/-- Raw price of juxtaposition, as function of bag. -/
def fare (b : Multiset (B.Gen v)) := s.raw x (Book.scene b)

theorem raw_congr {A D : P.Question v} (h : A.Same D) : s.raw x A = s.raw x D :=
  (h.map _).cost x.sound.invariant

theorem raw_nil : s.raw x (v := v) .nil = 0 :=
  ((Block.map_nil _).cost x.sound.invariant).trans (x.sound.cost_nil v)

theorem fare_eq {b : Multiset (B.Gen v)} {A : P.Question v} (h : Book.pile b = A.pile) :
    s.fare x b = s.raw x A :=
  s.raw_congr x (Block.pile_eq.mp ((Book.scene_pile b).trans h))

theorem fare_zero : s.fare x (v := v) 0 = 0 :=
  (s.fare_eq x (A := .nil) (by simp)).trans (s.raw_nil x)

theorem fare_add (a : Multiset (B.Gen v)) {b : Multiset (B.Gen v)} {A : P.Question v}
    (h : Book.pile b = A.pile) :
    s.fare x (a+b) = x.w.q.cost v ((s.heat a).prod (A.map s.mask.play)) :=
  (s.fare_eq x (A := (Book.scene a).prod A) (by rw [map_add,h,Block.prod_pile,Book.scene_pile])).trans
    ((Block.map_prod ..).cost x.sound.invariant)

variable {s x}

theorem Near.heat (n : s.Near x) {b : Multiset (B.Gen v)} (h : b.card ≤ P.s.T^60) :
    Warming x (v := v) (s.heat b) :=
  ⟨(Book.scene_size b).trans (by pay [h]),n.ready.rich (Book.scene_fits b)⟩

theorem Near.fare_lip (n : s.Near x) (b : Multiset (B.Gen v)) (i : B.Gen v)
    (h : b.card ≤ P.s.T^60) :
    |s.fare x (b + {i}) - s.fare x b| ≤ (P.s.M : ℝ)^24 := by
  rw [s.fare_add x b (Book.pile_singleton i)]
  have t := B.atom i.property
  exact (n.warm_marginal (n.heat h) i.val t.toSmall (by pay) t.clamp).trans (by pay)

end Seal

/-- Batch request: atom list per mode, repeat k times. -/
structure Ray (B : P.Book) where
  row (v : Option P.K.V) : SlotList (B.Gen v)
  size (v : Option P.K.V) : (row v).size ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T^12 ≤ k
  hi : k ≤ P.s.T^30

namespace Seal.Near

variable {s : Seal W B} {x : State W}
variable (n : s.Near x) (r : Ray B)

include n

/-- Smoothing setup on one mode; lip by marginal bound. -/
def window (v : Option P.K.V) : Window P (B.Gen v) where
  cost := s.fare x
  zero := s.fare_zero x
  lip := n.fare_lip
  card := B.gen_card v
  ray := (r.row v).bag
  size := ((r.row v).card_bag).trans_le (r.size v)
  k := r.k
  lo := r.lo
  hi := r.hi

end Seal.Near
end OAI.NumberTheory.EllipticRank.Inv.Palette
