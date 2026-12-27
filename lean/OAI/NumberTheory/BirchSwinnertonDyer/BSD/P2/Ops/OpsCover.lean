module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Split
import Mathlib.Tactic.Linarith

/-!
# More box rules

* A finite box cover suffices to cover the cut too.
* Shift bounds on operators can be intersected.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open NonemptyInterval

variable {d : Type} {D : Finset d} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

namespace Board
variable (b : Board D A L) {x : L} {B : Box d}

lemma W_avoid_one (h : ¬ b.W B ≤ x) {i} (hi : i ∈ D) (r : ℝ) :
    ∃ C ≤ B, ¬ b.W C ≤ x ∧ ((C i).snd ≤ r ∨ r ≤ (C i).fst) := by
  rw [← b.W_low_high hi B r, sup_le_iff, not_and_or] at h
  rcases h with h|h
  · refine ⟨_, ?_, h, Or.inl ?_⟩
    · intro j
      rcases eq_or_ne j i with rfl|hne
      · simp only [Box.low, Box.put_same]
        refine lePart_or.resolve_right fun e => h ?_
        rw [b.W_eq_bot hi (by simpa [Box.low])]
        exact bot_le
      · simp [Box.low,hne]
    · rw [Box.low, Box.put_same]
      exact lePart_snd
  · refine ⟨_, ?_, h, Or.inr ?_⟩
    · intro j
      rcases eq_or_ne j i with rfl|hne
      · simp only [Box.high, Box.put_same]
        refine gePart_or.resolve_right fun e => h ?_
        rw [b.W_eq_bot hi (by simpa [Box.high])]
        exact bot_le
      · simp [Box.high,hne]
    · rw [Box.high, Box.put_same]
      exact gePart_fst

lemma W_avoid (h : ¬ b.W B ≤ x) (s : Finset (d × ℝ)) :
    ∃ C ≤ B, ¬ b.W C ≤ x ∧
      ∀ i ∈ D, ∀ r, (i,r) ∈ s → (C i).snd ≤ r ∨ r ≤ (C i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, le_rfl, h, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨i,r⟩ := p
    obtain ⟨C,hC,hx,ha⟩ := ih
    by_cases hi : i ∈ D
    · obtain ⟨E,hE,hy,he⟩ := b.W_avoid_one hx hi r
      refine ⟨_, hE.trans hC, hy, fun j hj u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with h|h
      · cases h; exact he
      exact (ha j hj u h).imp ((hE j).2.trans ·) (·.trans (hE j).1)
    refine ⟨C,hC,hx,fun j hj u hu => ha j hj u ?_⟩
    exact (Finset.mem_insert.mp hu).resolve_left (by rintro h; cases h; exact hi hj)


lemma W_cover_open {ι : Type*} (s : Finset ι) (E : ι → Box d)
    (h : ∀ x : d → ℝ, (∀ i ∈ D, (B i).fst < x i ∧ x i < (B i).snd) →
      ∃ j ∈ s, ∀ i ∈ D, x i ∈ E j i) :
    b.W B ≤ s.sup (fun j => b.W (E j)) := by
  classical
  let r := s.biUnion fun j => D.biUnion fun i => {(i, (E j i).fst), (i, (E j i).snd)}
  by_contra h'
  obtain ⟨C,hC,hx,ha⟩ := b.W_avoid h' r
  let x := fun i => ((C i).fst + (C i).snd) / 2
  have hm : ∀ i ∈ D, (C i).fst < x i ∧ x i < (C i).snd := by
    intro i hi
    have hlen : 0 < (C i).length :=
      (C i).length_nonneg.lt_of_ne' fun he => hx (by rw [b.W_eq_bot hi he]; exact bot_le)
    dsimp [x]
    constructor <;> linarith only [show (C i).fst < (C i).snd from sub_pos.mp hlen]
  obtain ⟨j,hj,hj'⟩ := h x fun i hi =>
    ⟨(hC i).1.trans_lt (hm i hi).1, (hm i hi).2.trans_le (hC i).2⟩
  apply hx
  refine Finset.le_sup_of_le hj (b.W_compare ?_)
  intro i hi
  have he := mem_def.mp (hj' i hi)
  refine ⟨(ha i hi _ ?_).resolve_left (he.1.trans_lt (hm i hi).2).not_ge,
    (ha i hi _ ?_).resolve_right ((hm i hi).1.trans_le he.2).not_ge⟩ <;>
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨i,hi,by simp⟩⟩

lemma W_cover {ι : Type*} (s : Finset ι) (E : ι → Box d)
    (h : ∀ x, pointBox x ≤ B → ∃ j ∈ s, pointBox x ≤ E j) :
    b.W B ≤ s.sup (fun j => b.W (E j)) := by
  classical
  apply b.W_cover_open
  intro x hx
  obtain ⟨j,hj,he⟩ := h (fun i => if i ∈ D then x i else (B i).fst)
    (pointBox_le.mpr fun i => by
      split
      next hi => exact ⟨(hx i hi).1.le,(hx i hi).2.le⟩
      next => exact ⟨le_rfl,(B i).fst_le_snd⟩)
  exact ⟨j,hj,fun i hi => by simpa [hi] using pointBox_le.mp he i⟩

end Board

section
variable {u v w : NonemptyInterval ℝ} {x y : ℝ}

lemma mem_add_iff : x ∈ u + v ↔ ∃ y ∈ u, ∃ z ∈ v, x = y + z := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h₁,h₂⟩ : u.fst + v.fst ≤ x ∧ x ≤ u.snd + v.snd := h
    refine ⟨max u.fst (x-v.snd), ⟨le_max_left .., max_le u.fst_le_snd (sub_le_iff_le_add.mpr h₂)⟩,
      x-_, ?_, (add_sub_cancel _ _).symm⟩
    rw [mem_def, le_sub_comm, sub_le_comm]
    exact ⟨max_le (le_sub_iff_add_le.mpr h₁) (sub_le_sub_left v.fst_le_snd _), le_max_right ..⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨add_le_add hy.1 hz.1, add_le_add hy.2 hz.2⟩

lemma mem_clipInto (hu : x ∈ u) (hv : x ∈ v) : x ∈ clipInto u v := by
  rw [mem_def, clipInto_eq (hu.1.trans hv.2) (hv.1.trans hu.2)]
  exact ⟨max_le hu.1 hv.1,le_min hu.2 hv.2⟩

lemma clipInto_add : clipInto (w+u) (w+v) ≤ w + clipInto u v := by
  constructor
  · change w.fst + min (max u.fst v.fst) v.snd ≤
      min (max (w.fst+u.fst) (w.fst+v.fst)) (w.snd+v.snd)
    rw [add_min, add_max]
    exact min_le_min le_rfl (add_le_add_left w.fst_le_snd _)
  · change min (max (w.snd+u.snd) (w.fst+v.fst)) (w.snd+v.snd) ≤
      w.snd + min (max u.snd v.fst) v.snd
    rw [add_min, add_max]
    exact min_le_min (max_le_max le_rfl (add_le_add_left w.fst_le_snd _)) le_rfl

end

lemma pointBox_le_add_iff {x} {B C : Box d} :
    pointBox x ≤ B+C ↔ ∃ y z, pointBox y ≤ B ∧ pointBox z ≤ C ∧ x = y+z := by
  constructor
  · intro h
    have : ∀ i, ∃ y ∈ B i, ∃ z ∈ C i, x i = y+z := fun i => mem_add_iff.mp (h i)
    choose y hy z hz he using this
    exact ⟨y,z,hy,hz,funext he⟩
  · rintro ⟨y,z,hy,hz,rfl⟩
    exact add_le_add hy hz

@[simp] lemma Box.clip_self_eq (B : Box d) : B.clip B = B := Box.clip_self le_rfl

namespace Board.Bounds

variable {b : Board D A L} {a : A} {B C : Box d}

lemma clip (h : b.Bounds a B) (h' : b.Bounds a C) : b.Bounds a (B.clip C) := by
  intro E
  refine (le_inf (h' E) (h E)).trans ?_
  rw [b.W_inf]
  exact b.W_mono (fun _ => clipInto_add)

lemma inv {x} {u : Aˣ} (h : b.Bounds (u:A) (pointBox x)) :
    b.Bounds ↑u⁻¹ (pointBox (-x)) := by
  intro B
  rw [← b.push_le_push_iff u.isUnit, h.push_point u.isUnit, ← b.push_mul, add_assoc]
  simp

/-- Integer powers of a unit shifting by a point. -/
lemma zpow {x} {u : Aˣ} (h : b.Bounds (u:A) (pointBox x)) (n : ℤ) :
    b.Bounds ↑(u^n) (pointBox (n • x)) := by
  induction n using Int.induction_on with
  | zero => simpa using b.bounds_one
  | succ n ih => simpa [zpow_add, add_smul] using ih.mul h
  | pred n ih => simpa [sub_eq_add_neg,zpow_add,add_smul] using ih.mul h.inv

end Board.Bounds

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
