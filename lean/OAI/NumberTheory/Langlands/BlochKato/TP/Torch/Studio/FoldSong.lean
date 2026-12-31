module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Peak
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Hit
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Fold

/-!
# Packing scripts of equal cost

Given two tuned scripts of the same cost, choose full-wave lists.
Their difference lists each satisfy the same ceiling. Thus we can
choose a common cell count, still under that ceiling, and use perfect
folding for each script to hit the cyclic list system of that size.
The hit criterion gives the desired isomorphism. This proof also gives
a splitting from unrestricted lists onto each tuned script.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool}
open Stage

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
variable {S S' : Script V} {T : Script W}

namespace Peak

variable (p : Peak g S)

def diffs : VecRun (p.i.prod p.i) V :=
  follow r1 p.x - follow r2 p.x

def box (n : ℕ) : Finset V := (Set.finite_range (p.diffs n)).toFinset

lemma valid_diffs : Valid S p.diffs :=
  fun a => S.sub_mem ((p.valid.follow r1) a) ((p.valid.follow r2) a)

def count (n : ℕ) : ℕ+ :=
  ⟨Nat.card (ran p.diffs n) * 3, Nat.mul_pos Nat.card_pos (by decide)⟩

lemma count_gt (n) : (p.box n).card * 2 < (p.count n : ℕ) := by
  have e : (p.box n).card = Nat.card (ran p.diffs n) := by
    simp [box, ran]
    exact (Set.ncard_eq_toFinset_card _).symm
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left (by decide) Nat.card_pos

end Peak

abbrev cell (N : ℕ → ℕ+) (n) := ZMod (N n : ℕ)

lemma tiny_const (g : ℕ) (X : Type) : (dialScale g).Tiny (fun _ => X) :=
  tendsto_const_nhds.div_atTop (frame g).tends_R

lemma Low.pair {X : ℕ → Type} {x : Run i X} (a b : ∀ n, X n)
    (h : ∀ n j, x n j ∈ ({a n, b n} : Set (X n))) : Low g x := by
  classical
  refine LabScale.small_of_detected (fun n j => decide (x n j = a n))
    (tiny_const g Bool) (.of_forall fun n j k e => ?_)
  have e : x n j = a n ↔ x n k = a n := by simpa using e
  by_cases he : x n j = a n
  · exact he.trans (e.mp he).symm
  · exact ((h n j).resolve_left he : x n j = b n).trans
      (((h n k).resolve_left (mt e.mpr he) : x n k = b n).symm)

lemma Peak.ceiling (p : Peak g S) (h : Tuned g S) :
    Ceiling g (cell p.count) (cost g S) := by
  refine Ceiling.add_tiny (h.thrift p.valid_diffs) (tiny_const g (Fin 3))
    (.of_forall fun n => ?_)
  rw [← logCard_prod]
  refine logCard_le_of_card_le ?_
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  exact le_rfl

variable [Module ℚ V] [Module ℚ W]

lemma Peak.fold (p : Peak g S) (h : Tuned g S) {N : ℕ → ℕ+}
    (hn : p.count ≤ N) (hc : Ceiling g (cell N) (cost g S)) :
    ∃ t : Tune (chorusV g V) (chorus g (cell N)), (t.comp (out g S)).Bij := by
  choose f hf hi using fun n => perfect_fold (p.box n) (N n) ((p.count_gt n).trans_le (hn n))
  have ho : VoiceOK g f := by
    intro i x y
    rw [← map_add, sing_eq]
    exact Low.pair _ _ (fun _ _ => hf ..)
  refine ⟨ho.tune, Hits.bij ?_ h.shield (Shield.of_ceiling hc)⟩
  obtain ⟨z,hz⟩ := p.valid.enters g
  refine ⟨p.i,alter f p.x,p.wave,.of_forall fun n a b e => ?_,z,?_⟩
  · refine p.inj n (hi n _ _ ?_ e)
    exact (Set.Finite.mem_toFinset _).mpr ⟨(a,b),rfl⟩
  · rw [← ho.sing,hz]
    rfl

lemma Tuned.retract (h : Tuned g S) :
    ∃ t, Tune.comp t (out g S) = Tune.id (song g S) := by
  obtain ⟨p⟩ := h.peak
  obtain ⟨t,ht⟩ := p.fold h le_rfl (p.ceiling h)
  exact ⟨ht.inv.comp t, ht.inv_comp⟩

lemma Tuned.retract_rise (h : Tuned g S) (e : S ≤ S') :
    ∃ t, Tune.comp t (rise g e) = Tune.id (song g S) := by
  obtain ⟨t,ht⟩ := h.retract
  exact ⟨t.comp (out g S'),ht⟩

lemma Tuned.same (h : Tuned g S) (k : Tuned g T) (e : cost g S = cost g T) :
    ∃ t : Tune (song g S) (song g T), t.Bij := by
  obtain ⟨p⟩ := h.peak
  obtain ⟨q⟩ := k.peak
  have hc : Ceiling g (cell (p.count ⊔ q.count)) (cost g S) := by
    intro c he
    filter_upwards [p.ceiling h c he, q.ceiling k c (e ▸ he)] with n a b
    unfold cell
    change logCard (ZMod (max (p.count n) (q.count n) : ℕ+)) / _ ≤ _
    rcases le_total (q.count n) (p.count n) with l|l
    · rw [max_eq_left l]; exact a
    · rw [max_eq_right l]; exact b
  obtain ⟨_,ht⟩ := p.fold h le_sup_left hc
  rw [e] at hc
  obtain ⟨_,kt⟩ := q.fold k le_sup_right hc
  exact ⟨_,kt.symm.comp ht⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
