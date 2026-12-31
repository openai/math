module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Conditional vanishing tests by entropy

Each test is a (possibly non-invariant) predicate. From a position where it fails,
we must be able to pay (a fixed cost) to make it true forever.
If there is no simultaneous success avoiding a target set, this implies a cost
bound for reaching the target.

Used instead of projecting to complementary transverse regions in UPA.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open scoped ENNReal

variable {E : Point} {X : Type} [MulAction E.M X]

private noncomputable def bill (E : Point) [MulAction E.M X] (D : Set X) (x : X) :=
  E.cost {m | m • x ∈ D}

private theorem take {x : X} {D : Set X} {a b : ℝ≥0∞} {S : Set E.M}
    (h : a+b < bill E D x) (hp : E.cost S ≤ a) :
    ∃ m ∈ S, b < bill E D (m • x) := by
  by_contra! fail
  let T := {m : E.M | m • x ∈ D}
  refine h.not_ge ((E.valid.anti Set.inter_subset_right).trans ((E.valid.trans S T).trans
    (add_le_add hp ?_)))
  refine iSup₂_le fun m hm => ?_
  simpa [bill,T,mul_smul] using fail m hm

theorem meet_tests {ι : Type} [Fintype ι] {A D : Set X}
    (ha : E.Stable A) (hd : E.Stable D) (pay : ι → ℝ≥0∞) (good : ι → X → Prop)
    (h : ∑ i, pay i < E.h A D)
    (fix : ∀ i, ∀ x ∈ A, ¬ good i x →
      E.cost {m | ∀ n : E.M, good i (n • m • x)} ≤ pay i) :
    ∃ x ∈ A, x ∉ D ∧ ∀ i, good i x := by
  classical
  have aux (s : Finset ι) (x : X) (hx : x ∈ A) (high : ∑ i ∈ s, pay i < bill E D x) :
      ∃ m : E.M, m • x ∉ D ∧ ∀ i ∈ s, good i (m • x) := by
    induction s using Finset.strongInductionOn generalizing x with
    | _ s ih =>
      by_cases done : ∀ i ∈ s, good i x
      · refine ⟨1, ?_⟩
        rw [one_smul]
        refine ⟨fun bad => high.not_ge ?_, done⟩
        exact le_trans (E.le_h bad D) (by rw [hd.h_self]; exact zero_le)
      push Not at done
      obtain ⟨i,hi,hg⟩ := done
      rw [← Finset.add_sum_erase _ _ hi] at high
      obtain ⟨m,p,high⟩ := take high (fix i x hx hg)
      obtain ⟨n,hn,g⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ (ha m hx) high
      refine ⟨n*m, ?_⟩
      rw [mul_smul]
      exact ⟨hn, fun j hj => if h : j=i then h.symm ▸ p n else g j (by simp [h,hj])⟩
  simp only [Point.h, lt_iSup_iff] at h
  obtain ⟨x,hx,high⟩ := h
  obtain ⟨m,g,ok⟩ := aux Finset.univ x hx high
  exact ⟨_,ha m hx,g,fun i => ok i (Finset.mem_univ i)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
