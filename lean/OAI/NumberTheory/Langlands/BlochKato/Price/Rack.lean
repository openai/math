module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-! # Prices of blocks on two positions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O : Type} [CommRing O]

variable {K I : Type} [CommRing K] [Algebra O K] {s : Set I}

open scoped Classical

namespace Pre
variable (P : Pre O K s) {i j : s} (d : i ≠ j)
include d

lemma mark_gate {m : Mark I} (hm : m.On {i.val, j.val}) :
    P.mark m = P.gate i j ((P.frame i).c (m i)) ((P.frame j).c (m j)) P.u := by
  let a : P.toBase.Maps := fun l => (P.frame l).c (m l)
  have h : m.support.subtype (· ∈ s) ⊆ ({i, j} : Finset s) := by
    intro l hl
    have := hm (show l.val ∈ m.support from Finset.mem_subtype.mp hl)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton, ← Subtype.ext_iff] using this
  rw [show P.mark m = P.toBase.op {i, j} a P.u from
      (P.toBase.op_of_subset h (by
        intro l _ hl
        have k : m l = 0 := by simpa using hl
        rw [k, (P.frame l).c0, P.valid.eu])).symm, P.op_gate d]

open Corner

lemma label_gate {m : Mark I} (hm : m.On {i.val, j.val})
    {x} (hx : P.Local i j x) (p : Corner.Ob (P.S i)) (q : Corner.Ob (P.S j))
    (h : P.gate i j p.1 q.1 x = x) :
    P.label m x =
      P.gate i j (Corner.insert _ (P.frame i) (m i) p) (Corner.insert _ (P.frame j) (m j) q) x := by
  change P.t (P.mark m) x = _
  calc
    _ = P.t (P.gate i j _ _ P.u) (P.gate i j p.1 q.1 x) := by rw [P.mark_gate d hm, h]
    _ = P.gate i j (Corner.insert _ (P.frame i) (m i) p) (Corner.insert _ (P.frame j) (m j) q)
        (P.gate i j ((P.S i).L p.1) ((P.S j).L q.1) (P.t P.u x)) := by
          rw [← gate_t, gate_mul _ d]
          unfold Corner.insert
          rw [mul_assoc, mul_assoc ((P.S j).t _ _), (P.S i).left.gf, (P.S j).left.gf,
            idm, idm, (P.S i).tt, (P.S j).tt, (P.frame i).ce, (P.frame j).ce, idm, idm]
    _ = _ := by rw [P.gate_left d _ _ hx, h]

end Pre

namespace Corner

structure Rack {D : Site O} (p : ℕ → Ob D) (s : Finset ℕ) where
  c : ℕ → D.R
  r : ℕ → D.R
  hit (j) : c j * (p j).val = c j
  rc (i j) : i ∈ s → j ∈ s → r i * c j = if i = j then (p i).val else 0

namespace Rack
variable {D : Site O}

def natural (u : D.Frame) (p : ℕ → Ob D) (s : Finset ℕ) : Rack p s where
  c j := insert D u j (p j)
  r j := extract D u j (p j)
  hit _ := insert_hits ..
  rc i j _ _ := by
    split
    · subst j
      exact diagonal ..
    · exact separate D u ‹_› ..

lemma shift {p : ℕ → Ob D} {s} (R S : Rack p s) :
    ∃ x, ∀ j ∈ s, x * R.c j = S.c j := by
  use ∑ i ∈ s, S.c i * R.r i
  intro j hj
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j hj]
  · rw [mul_assoc, R.rc j j hj hj, ite_eq_left rfl, S.hit]
  · intro i hi h
    rw [mul_assoc, R.rc i j hi hj, ite_eq_right h, mul_zero]

def duo (p q : Ob D) (a b x y : D.R)
    (ha : a * p.1 = a) (hb : b * q.1 = b)
    (xa : x * a = p.1) (xb : x * b = 0)
    (ya : y * a = 0) (yb : y * b = q.1) :
    Rack (fun i => if i = 0 then p else q) {0, 1} where
  c j := if j = 0 then a else b
  r i := if i = 0 then x else y
  hit _ := by split <;> assumption
  rc i j hi hj := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [xa, xb, ya, yb]

end Rack
end Corner

namespace PairRack
open Corner
variable {P : Pre O K s} {i j : s} (d : i ≠ j)
    (h : P.V → ℝ) (mono : ∀ a b z, h (P.gate i j a b z) ≤ h z)
variable {A : ℕ → Ob (P.S i)} {B : ℕ → Ob (P.S j)} {l r : Finset ℕ}
variable {α : Type} (t : Finset α) (m : α → Mark I) (x : α → P.V)
include d mono

lemma rack_le (L L' : Rack A l) (R R' : Rack B r)
    (hm : ∀ k ∈ t, m k i ∈ l ∧ m k j ∈ r) :
    h (∑ k ∈ t, P.gate i j (L.c (m k i)) (R.c (m k j)) (x k)) ≤
      h (∑ k ∈ t, P.gate i j (L'.c (m k i)) (R'.c (m k j)) (x k)) := by
  obtain ⟨a, ha⟩ := L'.shift L
  obtain ⟨b, hb⟩ := R'.shift R
  refine le_trans (le_of_eq ?_) (mono a b _)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [P.gate_mul d, ha _ (hm k hk).1, hb _ (hm k hk).2]

lemma rack_price (L : Rack A l) (R : Rack B r)
    (hm : ∀ k ∈ t, m k i ∈ l ∧ m k j ∈ r)
    (on_pair : ∀ k ∈ t, (m k).On {i.val, j.val})
    (hx : ∀ k ∈ t, P.Local i j (x k))
    (fit : ∀ k ∈ t, P.gate i j (A (m k i)).val (B (m k j)).val (x k) = x k) :
    h (∑ k ∈ t, P.gate i j (L.c (m k i)) (R.c (m k j)) (x k)) =
      h (∑ k ∈ t, P.label (m k) (x k)) := by
  let L' := Rack.natural (P.frame i) A l
  let R' := Rack.natural (P.frame j) B r
  rw [le_antisymm (rack_le d h mono t m x L L' R R' hm) (rack_le d h mono t m x L' L R' R hm)]
  congr 1
  exact Finset.sum_congr rfl fun k hk =>
    (P.label_gate d (on_pair k hk) (hx k hk) _ _ (fit k hk)).symm

end PairRack

namespace PairRack
open Corner
variable [DecidableEq I] {P : Pre O K s}

lemma rack_pair {i j : s} (d : i ≠ j)
    (h : P.V → ℝ) (mono : ∀ a b z, h (P.gate i j a b z) ≤ h z)
    {A : ℕ → Ob (P.S i)} {B : ℕ → Ob (P.S j)}
    (L : Rack A {0, 1}) (R : Rack B {0, 1})
    {x y : P.V} (hx : P.Local i j x) (hy : P.Local i j y)
    (fx : P.gate i j (A 0).val (B 0).val x = x)
    (fy : P.gate i j (A 1).val (B 1).val y = y) :
    h (P.gate i j (L.c 0) (R.c 0) x + P.gate i j (L.c 1) (R.c 1) y) =
      h (P.pair {i.val, j.val} x y) := by
  let m := Mark.tag {i.val, j.val}
  let z (n : ℕ) := if n = 0 then x else y
  have mi (n) : m n i = n := by simp [m, Mark.tag]
  have mj (n) : m n j = n := by simp [m, Mark.tag]
  have g (n) : (m n).On {i.val, j.val} := by
    intro a ha
    simp [m, Mark.tag] at ha
    exact ha.1
  have hz (n) : P.Local i j (z n) := by unfold z; split <;> assumption
  have fit (n) (hn : n ∈ ({0, 1} : Finset ℕ)) :
      P.gate i j (A (m n i)).val (B (m n j)).val (z n) = z n := by
    rw [mi, mj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl
    · exact fx
    · exact fy
  have h := rack_price d h mono _ m z L R
    (fun n hn => by rw [mi, mj]; exact ⟨hn, hn⟩)
    (fun n _ => g n) (fun n _ => hz n) fit
  simp only [Finset.sum_insert (show 0 ∉ ({1} : Finset ℕ) by decide),
    Finset.sum_singleton, mi, mj] at h
  exact h

end PairRack

variable {C : Ac} [Tensor C]

namespace Corner

def both {D : Site O} {u : D.Frame} (F : TFun C (D.venue u)) (X Y) :
    Rack (fun i => if i = 0 then F X else F Y) {0, 1} :=
  Rack.duo _ _
    (stamp (F.map (bip.inl : Mor X (bip X Y))))
    (stamp (F.map (bip.inr : Mor Y (bip X Y))))
    (stamp (F.map (bip.fst : Mor (bip X Y) X)))
    (stamp (F.map (bip.snd : Mor (bip X Y) Y)))
    (stamp_spot _) (stamp_spot _)
    (by rw [← stamp_seq, ← AF.map_seq, bip.inl_fst, AF.map_aid]; rfl)
    (by rw [← stamp_seq, ← AF.map_seq, bip.inr_fst, AF.map_zero]; rfl)
    (by rw [← stamp_seq, ← AF.map_seq, bip.inl_snd, AF.map_zero]; rfl)
    (by rw [← stamp_seq, ← AF.map_seq, bip.inr_snd, AF.map_aid]; rfl)

end Corner

lemma PairMap.block_price [DecidableEq I] {P : Pre O K s} {i j : s}
    {B : TFun C.op (P.venue i)} {A : TFun C (P.venue j)}
    (m : PairMap P i j B A)
    (h : P.V → ℝ) (mono : ∀ a b z, h (P.gate i j a b z) ≤ h z)
    {X Y Z W} (f : Mor X Y) (g : Mor Z W) :
    h (m.val (bip.map f g)) = h (P.pair {i.val, j.val} (m.val f) (m.val g)) := by
  rw [bip.map, bip.lift, map_add, Mor.seq_assoc, Mor.seq_assoc bip.snd, m.around, m.around]
  exact PairRack.rack_pair m.ne h mono (Corner.both B X.op Z.op)
    (Corner.both A Y W) (m.lives f) (m.lives g) (m.fit f) (m.fit g)

end OAI.NumberTheory.Langlands.BlochKato.Price
