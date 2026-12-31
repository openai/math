module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Microlocal
public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local model computations on a frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Filter

variable {D : DivSys} {F : Fam D} {ι : Type} [Finite ι] (A : Framer F ι)
variable (T : F.HasTwists) (hl : ∀ e d, twist e (F.line d) = F.line (d + e))
variable {d : D} {p : Probe D}

include T in
lemma Framer.near_mix (hd : 0 ≤ d) {M N : ι → F.Model} (hm : ∀ i, A.Splits (M i))
    (hn : ∀ i, A.Splits (N i)) (h : ∀ i, Near d (M i) (N i)) :
    Near d (A.mix M) (A.mix N) := by
  obtain ⟨a,ha,h⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr
    fun i => (h i).eventually hd)).exists
  refine Near.of_bound ha (by rw [twist_mix T hn]; exact A.mix_mono fun i => (h i).1) ?_
  rw [twist_mix T hm]
  exact A.mix_mono fun i => (h i).2

include T in
lemma Framer.same_mix {M N : ι → F.Model} (hm : ∀ i, A.Splits (M i))
    (hn : ∀ i, A.Splits (N i)) (h : ∀ i, Same p (M i) (N i)) :
    Same p (A.mix M) (A.mix N) := by
  let := Fintype.ofFinite ι
  choose d hd dark near using h
  exact (A.near_mix T (Finset.sum_nonneg fun i _ => hd i) hm hn
    fun i => (near i).mono (Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ i))).same
      (Dark.sum fun i _ => dark i)

include hl in
lemma same_line {d e : D} (h : ∀ᶠ a in p.toFilter, a d = a e) :
    Same p (F.line d) (F.line e) := by
  refine Near.same (d:=|d-e|) (.of_bound zero_le_one ?_ ?_) ?_
  · rw [hl,one_smul]
    exact F.line_mono (sub_le_iff_le_add'.mp (le_abs_self _))
  · rw [hl,one_smul,abs_sub_comm]
    exact F.line_mono (sub_le_iff_le_add'.mp (le_abs_self _))
  · exact h.mono fun a ha => by change a (_ ⊔ _) = _; simp [ha]

namespace Framer

include T hl

lemma same_panel {d e : ι → D} (h : ∀ i, ∀ᶠ a in p.toFilter, a (d i) = a (e i)) :
    Same p (A.panel d) (A.panel e) :=
  A.same_mix T (fun _ => A.splits_line _) (fun _ => A.splits_line _) fun i =>
    same_line hl (h i)

lemma near_panel_ray (hd : 0 ≤ d) (t : ι → ℝ) :
    Near d F.free (A.panel fun i => t i • d) := by
  rw [← A.panel_zero]
  apply A.near_mix T hd (fun _ => A.splits_line _) (fun _ => A.splits_line _)
  intro i
  simpa only [hl,zero_add,Pi.zero_apply] using Near.step hd (t i) (F.line 0)

lemma near_panel_shift (hd : 0 ≤ d) (t : ι → ℝ) (x : ι → D) :
    Near d (A.panel x) (A.panel fun i => x i + t i • d) := by
  apply A.near_mix T hd (fun _ => A.splits_line _) (fun _ => A.splits_line _)
  intro i
  simpa only [hl] using Near.step hd (t i) (F.line (x i))

lemma near_panel_sum {κ : Type} {s : Finset κ} {g : κ → D} (hg : ∀ i ∈ s, 0 ≤ g i)
    (t : κ → ι → ℝ) (x : ι → D) :
    Near (∑ j∈s,g j) (A.panel x)
      (A.panel fun i => x i + ∑ j∈s,t j i • g j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.forall_mem_insert] at hg
    rw [Finset.sum_insert hj]
    refine ((ih hg.2).mono (le_add_of_nonneg_left hg.1)).trans ?_
    simp only [Finset.sum_insert hj]
    convert (A.near_panel_shift T hl hg.1 (t j) _).mono
      (le_add_of_nonneg_right (Finset.sum_nonneg hg.2)) using 1
    congr 1
    ext i
    rw [add_assoc,add_comm (t j i • g j)]

/-- Glue disjoint ray panels. -/
lemma paste_panel {κ : Type} {s : Finset κ} {g : κ → D} (hg : Split s g)
    (t : κ → ι → ℝ) :
    Paste F.free s g (fun j => A.panel fun i => t j i • g j)
      (A.panel fun i => ∑ j ∈ s,t j i • g j) where
  near := by simpa [panel_zero] using A.near_panel_sum T hl hg.nonneg t 0
  here j hj' := by
    classical
    obtain ⟨u,hj,rfl⟩ : ∃ u : Finset κ, j ∉ u ∧ s = insert j u :=
      ⟨_,Finset.notMem_erase _ _,(Finset.insert_erase hj').symm⟩
    simp only [Finset.sum_insert hj]
    exact (A.near_panel_sum T hl hg.tail.nonneg t _).here (hg.head hj)

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
