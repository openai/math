module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Win

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Support
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! # Loading the script -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope.Impl


open CategoryTheory Relay P3.Paired

variable {P : Config}

/-- Parameters for compiling a relay matrix. -/
structure Mode where
  /-- Source tier -/
  i : ℕ
  /-- Target tier -/
  o : ℕ
  /-- Root delay interval -/
  lo : ℝ
  hi : ℝ
  fast : Speed i o lo

namespace Mode
variable (m : Mode)

def spec (P : Config) (n : ℤ) : Spec P :=
  ⟨m.i, m.o, n.toNat+2, m.lo, m.hi⟩

variable {a b : ℤ}

def grid (P : Config) (n : ℤ) (p : Piece a b) : Grid P m.i a m.o b :=
  fun i j => (m.spec P n).code (p.entry i j)

abbrev Ready (P : Config) (n : ℤ) (l : ℕ) (p : Piece a b) :=
  Fan.Good P.range p (n.toNat+2) l m.lo m.hi

variable {n : ℤ} {l : ℕ} {p : Piece a b}
variable (g : m.Ready P n l p)
include g

lemma pack (i j) : (p.entry i j).All (m.spec P n).Input :=
  fun x hx => ⟨g.plain i j x hx,g.vertices i j x hx,g.delays i j x hx⟩


lemma reads {C : Type*} [Category* C] [Preadditive C] {X : Sys P C} {L : X.Laws}
    (F : Expansion L) (he : F.Epic) (h : Possible F) :
    Reads F (p.eval F.clipped) (m.grid P n p) :=
  Reads.of_fan he _ fun i j =>
    Spec.code_echo F h (m.spec P n) m.fast (m.pack g i j)

structure Allow (P : Config) (K k : ℕ) (d D : ℝ) : Prop where
  src : m.i ≤ K
  dst : m.o < K
  one : 1 ≤ k
  lo : d ≤ lower P m.lo
  hi : upper P m.hi ≤ D

lemma fine {c K k : ℕ} {d D : ℝ} (h : m.Allow P K k d D)
    (poly : Spec.complexity P (n.toNat+2) l ≤ (n.toNat+2)^c) :
    Grid.Fine (stock P K) c n k d D (m.grid P n p) :=
  fun i j => ((m.spec P n).controls (m.pack g i j) (g.len i j) (g.card i j)).weaken
    (stock_mono P (max_le h.src h.dst)) poly le_rfl h.one h.lo h.hi

end Mode

variable (P)

def core : Mode :=
  ⟨0,0,P.lo,6*P.T,.inr (by push_cast; linarith [P.min_le])⟩

def rise (k : ℕ) : Mode :=
  ⟨k,k+1,P.lo,6*P.T,.inr (by push_cast; linarith [P.min_le])⟩

def view : Mode := ⟨1,0,0,3*P.T,.inl (by decide)⟩

def aim (k : ℕ) : Mode :=
  ⟨0,k,((k:ℝ)+1)*P.lo,((k:ℝ)+2)*(6*P.T),
   .inr (by
     push_cast
     linarith [mul_le_mul_of_nonneg_left P.min_le (show 0 ≤ (k:ℝ)+1 by positivity)])⟩

lemma allow_core (k : ℕ) : (core P).Allow P (k+1) 1 (P.lo-0.1) (6*P.T+0.1) := by
  constructor <;> simp [core,lower,upper]
  · linarith [mul_le_mul_of_nonneg_left P.le_max (mesh_pos P).le,mesh_T P,mesh_pos P]
  · linarith [mesh_le P,mesh_T P]

lemma allow_view (k : ℕ) : (view P).Allow P (k+1) 1 (-0.1) (3*P.T+0.1) := by
  constructor <;> simp [view,lower,upper] <;> linarith [mesh_le P,mesh_T P]

lemma allow_aim (k : ℕ) : (aim P k).Allow P (k+1) (k+2) 9 (((k:ℝ)+2)*(6*P.T+0.1)) := by
  constructor <;> simp [aim,lower,upper]
  · have e : 9.9 ≤ (1-mesh P)*P.lo := by
      linarith [mul_le_mul_of_nonneg_left P.min_le
        (show 0 ≤ 1 - mesh P by linarith [mesh_le P]), mesh_le P]
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k), mesh_le P]
  · linarith [mesh_T P, mesh_le P, congrArg ((k:ℝ) * ·) (mesh_T P)]


def script : Script P where
  delta t n := (core P).grid P n (Recipe.delta P.range t n)
  readOld n := (view P).grid P n (Recipe.qOld P.range n)
  readNew n := (view P).grid P n (Recipe.qNew P.range n)
  spotOld k n := (aim P k).grid P n (Aim.old P.range n (k+1))
  spotNew k n := (aim P k).grid P n (Aim.new P.range n (k+1))

structure Ledger (cost : ℕ → ℤ → ℕ) : Prop where
  poly (k) : ∃ c : ℕ, ∀ n : ℤ, Spec.complexity P (n.toNat+2) (cost k n) ≤ (n.toNat+2)^c
  delta (k t n) : (core P).Ready P n (cost k n) (Recipe.delta P.range t n)
  qOld (k n) : (view P).Ready P n (cost k n) (Recipe.qOld P.range n)
  qNew (k n) : (view P).Ready P n (cost k n) (Recipe.qNew P.range n)
  old (k n) : (aim P k).Ready P n (cost k n) (Aim.old P.range n (k+1))
  new (k n) : (aim P k).Ready P n (cost k n) (Aim.new P.range n (k+1))

namespace Ledger
variable {P} {cost : ℕ → ℤ → ℕ} (g : Ledger P cost)
include g

lemma quality : (script P).Quality := by
  intro k
  obtain ⟨c,h⟩ := g.poly k
  refine ⟨stock P (k+1),c,stock_finite .., ?_⟩
  constructor
  · exact fun t n => (core P).fine (g.delta k t n) (allow_core P k) (h n)

  · exact fun n => (view P).fine (g.qOld k n) (allow_view P k) (h n)
  · exact fun n => (view P).fine (g.qNew k n) (allow_view P k) (h n)
  · exact fun n => (aim P k).fine (g.old k n) (allow_aim P k) (h n)
  · exact fun n => (aim P k).fine (g.new k n) (allow_aim P k) (h n)

lemma win {C : Type*} [Category* C] [Abelian C] {X : Sys P C} {L : X.Laws}
    (F : Expansion L) (he : F.Epic) (h : Possible F) :
    Win F (script P) where
  delta t n := by
    rw [Packet.delta_get]
    exact (core P).reads (g.delta 0 t n) F he h
  qOld n := (view P).reads (g.qOld 0 n) F he h
  qNew n := (view P).reads (g.qNew 0 n) F he h
  old k n := (aim P k).reads (g.old k n) F he h
  new k n := (aim P k).reads (g.new k n) F he h
  gain n k := by
    rw [Packet.delta_get]
    exact ⟨_,(rise P k).reads (g.delta k .p n) F he h⟩

end Ledger
end BSD.P4.Rope.Impl

namespace BSD.P4.Rope.Impl

/-! ## Bounds ledger -/

open Relay

variable (P : Config)

def baseFee (N : ℕ) := Recipe.cost P.range N
def chip (N : ℕ) := baseFee P N + N + 2
def fee (m : ℕ) (N : ℕ) := baseFee P N + m * chip P N
def price (k : ℕ) (n : ℤ) := fee P (k+1) (n.toNat+2)


private def Modest (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ n^c

namespace Modest
variable {f g : ℕ → ℕ}
private lemma const (a : ℕ) : Modest (fun _ => a) :=
  ⟨a, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _)⟩

private lemma id : Modest (fun n => n) :=
  ⟨1,fun _ _ => by rw [pow_one]⟩

private lemma add (a : Modest f) (b : Modest g) : Modest (fun n => f n + g n) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  refine ⟨max c d + 1, fun n h => ?_⟩
  calc
    _ ≤ n^c + n^d := Nat.add_le_add (hc _ h) (hd _ h)
    _ ≤ n^max c d + n^max c d := by gcongr <;> omega
    _ ≤ _ := by rw [← mul_two,pow_succ]; gcongr


private lemma mul (a : Modest f) (b : Modest g) : Modest (fun n => f n * g n) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨c+d,fun n h => by rw [pow_add]; exact Nat.mul_le_mul (hc n h) (hd n h)⟩

private lemma pow (a : Modest f) (k : ℕ) : Modest (fun n => f n ^ k) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨c*k,fun n h => by rw [pow_mul]; exact Nat.pow_le_pow_left (hc n h) k⟩

private lemma budget (m : ℕ) : Modest (fun n => Spec.complexity P n (fee P m n)) := by
  have f : Modest (baseFee P) := mul (const _) (pow (add id (const 1)) 4)
  have p : Modest (fee P m) := add f (mul (const m) (add (add f id) (const 2)))
  exact add (add (add (const 3) (mul p (const 7))) (const 3))
    (add p (mul (add p (const 1)) (mul (const _) id)))

end Modest

open P3.Paired

variable {N : ℕ}

lemma baseFee_mono : Monotone (baseFee P) := by
  intro x y h
  unfold baseFee Recipe.cost
  gcongr

lemma delta_budget (t : Tag) (n : ℤ) (hn : n.toNat+2 ≤ N) :
    Fan.Good P.range (Recipe.delta P.range t n) N (baseFee P N) P.lo (6*P.T) := by
  have le : (n+2).toNat ≤ N := by omega
  exact ((Recipe.bounds P.range).delta_good t n).mono le (baseFee_mono P le) le_rfl le_rfl

lemma diag_budget (n : ℤ) (hn : n.toNat+2 ≤ N) :
    Fan.Good P.range (Aim.diag P.range n) N (baseFee P N+1) P.lo (6*P.T) :=
  (delta_budget P .p n hn).neg.cost (Nat.le_succ _)

lemma cross_budget (i j : ℤ) (e : i+1 = j) (hn : i.toNat+2 ≤ N) :
    Fan.Good P.range (Aim.cross P.range i j e) N (baseFee P N+1) P.lo (6*P.T) := by
  subst j
  exact ((delta_budget P .a i hn).add (delta_budget P .c i hn)).neg

lemma both_budget (n : ℤ) (hn : n.toNat+2 ≤ N) (m : ℕ) :
    Fan.Good P.range (Aim.old P.range n m) N (fee P m N)
        (m*P.lo) (((m:ℝ)+1)*(6*P.T)) ∧
    Fan.Good P.range (Aim.new P.range n m) N (fee P m N)
        (m*P.lo) (((m:ℝ)+1)*(6*P.T)) := by
  induction m with
  | zero =>
    have le : n.toNat ≤ N := by omega
    simp only [Aim.old,Aim.new,fee,zero_mul,add_zero,Nat.cast_zero,zero_add,one_mul]
    constructor
    · exact ((Recipe.bounds P.range).iOld_good n).mono le (baseFee_mono P le)
        le_rfl (show 2*P.T ≤ 6*P.T by linarith [P.pos])
    · exact ((Recipe.bounds P.range).residual_good n).mono le (baseFee_mono P le)
        le_rfl (by linarith [P.pos])
  | succ m ih =>
    rw [Aim.old,Aim.new,
        show ((m+1:ℕ):ℝ)*P.lo = P.lo + m*P.lo by push_cast; ring,
        show (((m+1:ℕ):ℝ)+1)*(6*P.T) = 6*P.T + ((m:ℝ)+1)*(6*P.T) by push_cast; ring,
        show fee P (m+1) N = baseFee P N+1 + fee P m N + N + 1 by unfold fee chip; ring]
    have le : (n-1).toNat+2 ≤ N := by omega
    exact ⟨((diag_budget P _ le).comp ih.1).add ((cross_budget P _ _ _ le).comp ih.2),
           ((diag_budget P _ hn).comp ih.2).cost (Nat.le_succ _)⟩


lemma aim_ready (k : ℕ) (n : ℤ) :
    (aim P k).Ready P n (price P k n) (Aim.old P.range n (k+1)) ∧
    (aim P k).Ready P n (price P k n) (Aim.new P.range n (k+1)) := by
  simpa only [Mode.Ready,aim,price,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    using both_budget P n le_rfl (k+1)

private lemma qcost (k : ℕ) (n : ℤ) :
    Recipe.cost P.range n.toNat ≤ price P k n :=
  (baseFee_mono P (Nat.le_add_right n.toNat 2)).trans (Nat.le_add_right _ _)

lemma ledger : Ledger P (price P) where
  poly k := by
    obtain ⟨c,h⟩ := Modest.budget P (k+1)
    exact ⟨c, fun n => h _ (Nat.le_add_left ..)⟩
  delta k t n := (delta_budget P t n le_rfl).cost (Nat.le_add_right ..)
  qOld k n := ((Recipe.bounds P.range).qOld_good n).mono
      (Nat.le_add_right ..) (qcost P k n) le_rfl le_rfl
  qNew k n := ((Recipe.bounds P.range).qNew_good n).mono
      (Nat.le_add_right ..) (qcost P k n) le_rfl le_rfl
  old k n := (aim_ready P k n).1
  new k n := (aim_ready P k n).2

lemma script_quality : (script P).Quality := (ledger P).quality


open CategoryTheory
variable {P} {C : Type*} [Category* C]

lemma script_win [Abelian C] {X : Sys P C} {l : X.Laws}
    (F : Expansion l) (he : F.Epic) :
    Win F (script P) :=
  (ledger P).win F he (fun _ ne => F.clipped_fits.exists_fits _ ne)

lemma script_local [Preadditive C] {X : Sys P C} (h : X.Laws) (split : X.Split) :
    (script P).Sound X ∧ (script P).Pulse X := by
  have : (preadditiveYoneda (C := C)).Additive := by
    constructor; intro a b f g; ext T g; exact Preadditive.comp_add ..
  let F := Expansion.chosen (h.map preadditiveYoneda)
  have w := script_win F (F.epic_of_split (split.map preadditiveYoneda))
  exact ⟨w.sound.of_map preadditiveYoneda,w.pulse.of_map preadditiveYoneda⟩

end BSD.P4.Rope.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
