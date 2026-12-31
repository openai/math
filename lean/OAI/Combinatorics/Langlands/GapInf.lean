module

public import OAI.Combinatorics.Langlands.GapSup

/-! Bounds on gaps of finite meets. -/

@[expose] public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

variable {ι α : Type*}

section

variable [Lattice α] [Ranked α] [OrderTop α]

theorem gap_finset_inf (s : Finset ι) (f g : ι → α) :
    gap (s.inf f) (s.inf g) ≤ ∑ i ∈ s, gap (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, gap_self, Finset.sum_empty, le_refl]
  | insert i s hi ih =>
    simp only [Finset.inf_insert, Finset.sum_insert hi]
    exact (gap_inf₂ ..).trans (add_le_add le_rfl ih)

theorem gap_finset_inf_right (s : Finset ι) (f : ι → α) (x : α) :
    gap x (s.inf f) ≤ ∑ i ∈ s, gap x (f i) :=
  (gap_mono_left (Finset.le_inf fun _ _ => le_refl x) _).trans
    (gap_finset_inf s (fun _ => x) f)

end

variable [CompleteLattice α] [Ranked α] [Fintype ι]

theorem gap_iInf_finite (f g : ι → α) : gap (⨅ i, f i) (⨅ i, g i) ≤ ∑ i, gap (f i) (g i) := by
  simpa only [Finset.inf_univ_eq_iInf] using gap_finset_inf Finset.univ f g

theorem gap_iInf_right_finite (f : ι → α) (x : α) :
    gap x (⨅ i, f i) ≤ ∑ i, gap x (f i) := by
  simpa only [Finset.inf_univ_eq_iInf] using gap_finset_inf_right Finset.univ f x

end OAI.Combinatorics.Langlands
