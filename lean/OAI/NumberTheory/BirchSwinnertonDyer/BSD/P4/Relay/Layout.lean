module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich

/-!
# Layout of relay pairing formulas

Our lane `n : ℤ` is the **ambient** value on `initial n`.
More precisely, the result of cancelling the layers lives on the
residual summands there. Off those summands (e.g. in inactive
parts of the packet) we put basic pairs. The `delta` recipe
contains the perturbation added to the basic pairing.

The `Recipe.Bounds` report and `Packet.BlockLaws` below collect
statements on these formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay
open P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]

/-! ## Relabeling at equal indices

Primed formulas take explicit indices in order to give unsullied
formulas for some operations on sums. -/

namespace Recipe

variable (s : Scale)

def qOld' (i n : ℤ) (h : i+1 = n) : Piece n i :=
  h ▸ projOld s i

def qNew' (i n : ℤ) (h : i+1 = n) : Piece n n :=
  h ▸ projNew s i

def iOld' (i n : ℤ) (h : i+1 = n) : Piece i n :=
  h ▸ secOld s i

/-- To old lane, indexed by degree. -/
def qOld (n : ℤ) : Piece n (n-1) :=
  qOld' s _ n (sub_add_cancel ..)

/-- To new lane, indexed by degree. -/
def qNew (n : ℤ) : Piece n n :=
  qNew' s _ n (sub_add_cancel ..)

/-- From old lane. -/
def iOld (n : ℤ) : Piece (n-1) n :=
  iOld' s _ n (sub_add_cancel ..)

/- From new lane we always use `residual n`. -/

/-- Perturbation recipes. -/
def delta : ∀ (t : Tag) (i : ℤ), Piece i (t.dst i)
  | .a => deltaA s
  | .b => deltaB s
  | .c => deltaC s
  | .p => deltaP s

/-- Delay and cost bounds for the pairing formulas. -/
structure Bounds (s : Scale) : Prop where
  residual_good (n : ℤ) :
    Fan.Good s (residual n) n.toNat (cost s n.toNat) 0 0
  latch_good (n : ℤ) :
    Fan.Good s (latch s n) n.toNat (cost s n.toNat) 0 s.horizon
  qOld_good (n : ℤ) :
    Fan.Good s (qOld s n) n.toNat (cost s n.toNat) 0 (3*s.horizon)
  qNew_good (n : ℤ) :
    Fan.Good s (qNew s n) n.toNat (cost s n.toNat) 0 (3*s.horizon)
  iOld_good (n : ℤ) :
    Fan.Good s (iOld s n) n.toNat (cost s n.toNat) 0 (2*s.horizon)
  delta_good (t : Tag) (n : ℤ) :
    Fan.Good s (delta s t n) (n+2).toNat (cost s (n+2).toNat) s.lo (6*s.horizon)
  wRaw_good (n : ℤ) :
    Fan.Good s (wRaw s n) (n+1).toNat (cost s (n+1).toNat) s.lo (2*s.horizon)

end Recipe


namespace Fan

variable {I J : Face} (R : Packet C) (f : Fan I J)

@[reassoc] lemma unit_eval : R.unit I ≫ f.eval R = f.eval R := by
  simp only [eval, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← root_atRoot, R.unit_root_assoc]

@[reassoc] lemma eval_unit : f.eval R ≫ R.unit J = f.eval R := by
  simp only [eval, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← atRoot_root, Category.assoc, R.root_unit]

end Fan

namespace Packet

variable (R : Packet C) (s : Scale)

abbrev lane (i : ℤ) := R.X (initial i)

/-- Residual projector. -/
def residual (i : ℤ) : R.lane i ⟶ R.lane i :=
  (Recipe.residual i).eval R

/-- Perturbation. -/
def delta : Blocks R.lane :=
  .of fun t i => (Recipe.delta s t i).eval R

lemma delta_get (t : Tag) (i : ℤ) :
    (R.delta s).get t i = (Recipe.delta s t i).eval R :=
  Blocks.of_apply ..

def blocks : Blocks R.lane := .basic R.lane + R.delta s

lemma blocks_sub : R.blocks s - Blocks.basic R.lane = R.delta s := by
  rw [blocks, add_sub_cancel_left]


variable (S : Sums R.lane)

/-- Local projection. -/
def q (n : ℤ) : R.lane n ⟶ (S n).pt :=
  (S n).lift ((Recipe.qOld s n).eval R) ((Recipe.qNew s n).eval R)

/-- Local section on residuals. -/
def sec (n : ℤ) : (S n).pt ⟶ R.lane n :=
  (S n).desc ((Recipe.iOld s n).eval R) (R.residual n)

@[reassoc] lemma unit_q (n : ℤ) :
    R.unit (initial n) ≫ R.q s S n = R.q s S n := by
  rw [q, BinSum.comp_lift, Fan.unit_eval, Fan.unit_eval]

@[reassoc] lemma sec_unit (n : ℤ) :
    R.sec s S n ≫ R.unit (initial n) = R.sec s S n := by
  rw [sec, residual, BinSum.desc_comp, Fan.eval_unit, Fan.eval_unit]

lemma unit_eq_zero {n : ℤ} (h : n ≤ 0) : R.unit (initial n) = 0 := by
  rw [initial_empty h, R.void]

lemma q_eq_zero {n : ℤ} (h : n ≤ 0) : R.q s S n = 0 := by
  rw [← unit_q, unit_eq_zero R h, Limits.zero_comp]

lemma sec_eq_zero {n : ℤ} (h : n ≤ 0) : R.sec s S n = 0 := by
  rw [← sec_unit, unit_eq_zero R h, Limits.comp_zero]


/-- Diagonal residual idempotent. -/
def both (n : ℤ) : (S n).pt ⟶ (S n).pt :=
  (S n).map (S n) (R.residual _) (R.residual _)

/-- Layer projection on the initial face. -/
def latch (n : ℤ) : R.lane n ⟶ R.lane n :=
  (Recipe.latch s n).eval R

open SharedCat

structure BlockLaws (R : Packet C) (s : Scale) : Prop where
  isDiff : IsDiff (R.blocks s)
  residual_sq (n : ℤ) : R.residual n ≫ R.residual n = R.residual n
  residual_delta (t : Tag) (i : ℤ) :
    R.residual i ≫ (R.delta s).get t i = (R.delta s).get t i
  delta_residual (t : Tag) (i : ℤ) :
    (R.delta s).get t i ≫ R.residual (t.dst i) = (R.delta s).get t i
  ins_latch {n : ℤ} {I j} (e : Adds j I (initial n)) (h : (j : ℤ) < n-1) :
    R.ins e ≫ R.latch s n = 0
  latch_universal {n : ℤ} {X : C} (B : R.lane n ⟶ X)
      (h : R.unit (initial n) ≫ B = B)
      (h' : ∀ {I j} (e : Adds j I (initial n)), (j : ℤ) < n-1 → R.ins e ≫ B = 0) :
    R.latch s n ≫ B = B
  q_both (S : Sums R.lane) (n : ℤ) :
    R.q s S n ≫ R.both S n = R.q s S n
  both_sec (S : Sums R.lane) (n : ℤ) :
    R.both S n ≫ R.sec s S n = R.sec s S n

  sec_q (S : Sums R.lane) (n : ℤ) :
    R.sec s S n ≫ R.q s S n = R.both S n
  q_sec (S : Sums R.lane) (n : ℤ) :
    R.q s S n ≫ R.sec s S n = R.latch s n
  q_chain (S : Sums R.lane) (n : ℤ) (h : 0 ≤ n) :
    R.ins (Recipe.adds n h) ≫ R.q s S (n+1) = R.q s S n ≫ (R.blocks s).d S n
  residual_one : R.residual 1 = R.unit (initial 1)
  q_one (S : Sums R.lane) :
    R.q s S 1 = R.unit (initial 1) ≫ (S 1).inr
  sec_one (S : Sums R.lane) :
    R.sec s S 1 = (S 1).snd ≫ R.unit (initial 1)

namespace BlockLaws
attribute [reassoc] residual_sq residual_delta delta_residual ins_latch
  q_both both_sec sec_q q_sec q_chain

variable {R s} (h : R.BlockLaws s) (S : Sums R.lane)
include h

lemma residual_inter : Inter (R.blocks s) (R.blocks s) R.residual :=
  (Blocks.basic_inter _).add_blocks <| Inter.of_get fun _ _ =>
    (h.residual_delta ..).trans (h.delta_residual ..).symm

@[reassoc] lemma latch_q (n : ℤ) :
    R.latch s n ≫ R.q s S n = R.q s S n := by
  rw [← h.q_sec S, Category.assoc, h.sec_q, h.q_both]

@[reassoc] lemma ins_q {n : ℤ} {I j} (e : Adds j I (initial n)) (hj : (j : ℤ) < n-1) :
    R.ins e ≫ R.q s S n = 0 := by
  rw [← h.latch_q, h.ins_latch_assoc e hj, Limits.zero_comp]

end BlockLaws

namespace Map
variable {R} {R' : Packet C}

@[reassoc] lemma residual_f (m : R.Map R') (n : ℤ) :
    R.residual n ≫ m.f (initial n) = m.f (initial n) ≫ R'.residual n :=
  Fan.naturality m (Recipe.residual n)

lemma delta_inter (m : R.Map R') :
    Inter (R.delta s) (R'.delta s) (fun n => m.f (initial n)) := by
  refine Inter.of_get fun t i => ?_
  rw [delta_get, delta_get, Fan.naturality]

lemma inter (m : R.Map R') :
    Inter (R.blocks s) (R'.blocks s) (fun n => m.f (initial n)) :=
  (Blocks.basic_inter _).add_blocks (delta_inter s m)

variable (S' : Sums R'.lane)

@[reassoc] lemma q_f (m : R.Map R') (n : ℤ) :
    R.q s S n ≫ (S n).map (S' n) (m.f _) (m.f _) = m.f (initial n) ≫ R'.q s S' n := by
  rw [q, BinSum.lift_map, q, BinSum.comp_lift, Fan.naturality, Fan.naturality]

@[reassoc] lemma sec_f (m : R.Map R') (n : ℤ) :
    R.sec s S n ≫ m.f (initial n) =
    (S n).map (S' n) (m.f _) (m.f _) ≫ R'.sec s S' n := by
  rw [sec, BinSum.desc_comp, sec, BinSum.map_desc, Fan.naturality, residual_f]

end Map
end Packet
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer
