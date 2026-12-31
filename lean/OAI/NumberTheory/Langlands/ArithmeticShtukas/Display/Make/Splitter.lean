module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
import Mathlib.Tactic.LinearCombination

/-!
Split a slot among finitely many patches, allowing error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

namespace Splitter
variable {C : Ac} [Abel C] [Measured C] {A B X Y : C} {J : Type}

def null (s : Finset J) (f : J → Mor A B) : Sb A :=
  s.inf fun i => (f i).ker

lemma estimate (p : Sb A) (s : Finset J) (f : J → Mor A B) :
    rk p ≤ ∑ i ∈ s, rk ((f i).push p) + rk (p ⊓ null s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [null]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, show null (insert i s) f = (f i).ker ⊓ null s f from
      Finset.inf_insert]
    have h := rk_push_add (f i) (p ⊓ null s f)
    rw [inf_assoc, inf_comm (null s f)] at h
    have k := rk_mono ((f i).push_mono (inf_le_left (a := p) (b := null s f)))
    linear_combination ih + k - h

variable [Fintype J] [DecidableEq J]

def alone (p : Sb A) (f : J → Mor A B) (i : J) : Sb A :=
  p ⊓ null (Finset.univ.erase i) f

def eye (p : Sb A) (f : J → Mor A B) (i : J) : Sb B :=
  (f i).push (alone p f i)

omit [Measured C] in
lemma cost (p : Sb A) (f : J → Mor A B) (i : J) :
    alone p f i ⊓ (f i).ker = p ⊓ null Finset.univ f := by
  rw [alone, inf_assoc, inf_comm _ (f i).ker]
  unfold null
  rw [← Finset.inf_insert (f := fun j => (f j).ker), Finset.insert_erase (Finset.mem_univ i)]

lemma total (p : Sb A) (f : J → Mor A B) : ∑ i, rk (eye p f i) ≤ rk p := by
  have aux (s : Finset J) :
      ∑ i ∈ s, rk (eye p f i) + rk (p ⊓ null s f) ≤ rk p := by
    induction s using Finset.induction_on with
    | empty => simp [null]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, show null (insert i s) f = (f i).ker ⊓ null s f from
        Finset.inf_insert]
      have h := rk_push_add (f i) (p ⊓ null s f)
      rw [inf_assoc, inf_comm (null s f)] at h
      have k : rk (eye p f i) ≤ rk ((f i).push (p ⊓ null s f)) :=
        rk_mono ((f i).push_mono (inf_le_inf_left _ (Finset.inf_mono
          (Finset.subset_erase.mpr ⟨Finset.subset_univ _,hi⟩))))
      linear_combination ih + k + h
  exact (le_add_of_nonneg_right ((len C).nonneg _)).trans (aux Finset.univ)

lemma eye_lower (p : Sb A) (f : J → Mor A B) (i : J)
    (size : len C A = (Fintype.card J : ℝ) * len C B) :
    gap ⊤ (eye p f i) ≤ gap ⊤ p + rk (null Finset.univ f) := by
  let s := Finset.univ.erase i
  have h : rk p ≤ ∑ _j ∈ s, len C B + rk (alone p f i) :=
    (estimate p s f).trans (add_le_add (Finset.sum_le_sum fun j _ =>
      (rk_mono le_top).trans (by simp)) le_rfl)
  have hc : ∑ _j ∈ s, len C B + len C B = len C A := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), size]
    simp
  have eq := rk_push_add (f i) (alone p f i)
  rw [cost] at eq
  have k : rk (p ⊓ null Finset.univ f) ≤ rk (null Finset.univ f) := rk_mono inf_le_right
  rw [gap_top, gap_top, eye]
  linear_combination h + hc - eq + k

omit [Measured C] [Fintype J] [DecidableEq J] in
lemma mem_null {s : Finset J} {f : J → Mor A B} {v : El A} :
    v ∈ null s f ↔ ∀ i ∈ s, f i v = 0 := by
  classical
  unfold null
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [ih, Mor.mem_ker]

def err (m : Mor A B) (n : Mor X Y) (f : Mor A X) (g : Mor B Y) : Mor A Y :=
  (m ≫ₐ g) - (f ≫ₐ n)

lemma into {m : Mor A B} (n : Mor X Y) (f : Mor A X) (g : Mor B Y)
    {p} (hp : p ≤ m.ker) :
    gap (f.push p) n.ker ≤ rk (err m n f g).range := by
  let e := err m n f g
  rw [Mor.gap_gc, gap]
  have h : p ⊓ e.ker ≤ p ⊓ f.pull n.ker := by
    rintro x ⟨hx,e0⟩
    have eq := Mor.mem_ker.mp e0
    unfold e at eq
    rw [err, Mor.sub_apply, Mor.seq_apply, Mor.seq_apply,
      Mor.mem_ker.mp (hp hx), Mor.map_zero, sub_eq_zero] at eq
    exact ⟨hx, Mor.mem_ker.mpr eq.symm⟩
  have k : rk (e.push p) ≤ rk e.range := rk_mono (by
    rw [← Mor.push_top]
    exact e.push_mono le_top)
  linear_combination k + rk_mono h - rk_push_add e p

lemma onto {m : Mor A B} (n : J → Mor X Y) (f : J → Mor A X) (g : J → Mor B Y)
    {p} (hp : m.range ≤ p) (size : len C A = (Fintype.card J : ℝ) * len C X) (i : J) :
    gap (n i).range (eye p g i) ≤
      (∑ j, rk (err m (n j) (f j) (g j)).range) + rk (null Finset.univ f) := by
  let e (j : J) := err m (n j) (f j) (g j)
  let u := null Finset.univ e
  have h : (n i).push (eye u f i) ≤ eye p g i := by
    rintro _ ⟨_, ⟨x, ⟨hx, hx'⟩, rfl⟩, rfl⟩
    have eq (j) : g j (m x) = n j (f j x) := by
      have k := mem_null.mp hx j (Finset.mem_univ _)
      unfold e err at k
      rw [Mor.sub_apply, sub_eq_zero, Mor.seq_apply, Mor.seq_apply] at k
      exact k
    refine ⟨m x, ⟨hp ⟨x,rfl⟩, mem_null.mpr fun j hj => ?_⟩, eq i⟩
    rw [eq, mem_null.mp hx' j hj, Mor.map_zero]
  rw [← Mor.push_top]
  refine (gap_anti_right h _).trans (((n i).gap_push _ _).trans
    ((eye_lower u f i size).trans (add_le_add ?_ le_rfl)))
  have k := estimate ⊤ Finset.univ e
  simp only [Mor.push_top, top_inf_eq] at k
  rw [gap, top_inf_eq]
  exact sub_le_iff_le_add.mpr k

end Splitter
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
