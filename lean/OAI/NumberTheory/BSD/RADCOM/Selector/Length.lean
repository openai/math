module
public import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length

/-! Length formulas for selectors. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Selector

open Sheet Set OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] {X : C.Ob} {α : Type*}
  (P : Selector X.End α) {s t : Set α} {U V : C.Cut}

theorem len_cut_union (h : Disjoint s t) :
    len (P.cut (s ∪ t)) = len (P.cut s) + len (P.cut t) := by
  rw [P.cut_union, ← len_val, (P.disjoint_cut h).eq_bot]
  simp

theorem len_cut_finset (s : Finset α) :
    len (P.cut ↑s) = ∑ a ∈ s, len (P.cut {a}) := by
  rw [P.cut_finset, (P.supIndep_cut s).len_sup]

theorem sum_len_cut [Fintype α] : ∑ a, len (P.cut {a}) = X.rk :=
  P.direct.rk_eq.symm

variable {P} in
theorem Stable.len_inf_finset (h : P.Stable U) (s : Finset α) :
    len (U ⊓ P.cut ↑s) = ∑ a ∈ s, len (U ⊓ P.cut {a}) := by
  rw [h.inf_finset]
  exact ((P.supIndep_cut s).mono (fun _ _ ↦ inf_le_right)).len_sup

section
variable [Fintype α]

theorem sum_len_inf_le (U : C.Cut) : ∑ a, len (U ⊓ P.cut {a}) ≤ len U := by
  rw [← P.direct.len_sup (fun _ ↦ inf_le_right)]
  exact len_mono (Finset.sup_le fun _ _ ↦ inf_le_left)

variable {P}

theorem Stable.sum_len_inf (h : P.Stable U) : ∑ a, len (U ⊓ P.cut {a}) = len U := by
  rw [← h.len_inf_finset, Finset.coe_univ, P.cut_univ, inf_eq_left.mpr h.le_full]

theorem stable_of_le_sum_len_inf [C.Ranked]
    (h : len U ≤ ∑ a, len (U ⊓ P.cut {a})) : P.Stable U := by
  rw [P.stable_iff_recompose]
  rw [← P.direct.len_sup (fun _ ↦ inf_le_right)] at h
  by_contra ne
  exact (strictMono_len ((Finset.sup_le fun _ _ ↦ inf_le_left).lt_of_ne ne)).not_ge h
end

variable {ι : Type*}

theorem len_cut_biUnion {f : ι → Set α} (h : Pairwise (Function.onFun Disjoint f))
    (t : Finset ι) :
    len (P.cut (⋃ i ∈ t, f i)) = ∑ i ∈ t, len (P.cut (f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    apply P.len_cut_union
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx'
    exact disjoint_left.mp (h (show i ≠ j by rintro rfl; exact hi hj)) hx hjx

theorem sum_len_cut_le {f : ι → Set α} (h : Pairwise (Function.onFun Disjoint f))
    (t : Finset ι) :
    ∑ i ∈ t, len (P.cut (f i)) ≤ X.rk := by
  rw [← P.len_cut_biUnion h]
  exact len_mono (P.cut_le_full _)

theorem event_eq_zero_of_infinite [C.Ranked] [Infinite ι] {f : ι → Set α}
    (h : Pairwise (Function.onFun Disjoint f))
    (he : ∀ i, len (P.cut s) ≤ len (P.cut (f i))) :
    P s = 0 := by
  apply Ob.Hom.ext
  apply (Arr.eq_zero_iff_im (P s).on).mpr
  rw [P.im_event]
  by_contra ne
  have hp := strictMono_len (bot_lt_iff_ne_bot.mpr ne)
  rw [Cut.len_bot] at hp
  obtain ⟨n, hn⟩ := exists_nat_gt (X.rk / len (P.cut s))
  apply ((div_lt_iff₀ hp).mp hn).not_ge
  obtain ⟨t, rfl⟩ := Infinite.exists_subset_card_eq ι n
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun i _ ↦ he i).trans (P.sum_len_cut_le h t)

end OAI.NumberTheory.BSD.RADCOM.Selector
