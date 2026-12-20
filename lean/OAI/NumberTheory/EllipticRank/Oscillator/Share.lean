module
public import OAI.NumberTheory.EllipticRank.Oscillator.Drift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
namespace HFinset
open Growth
variable {I : Obj} {G : Scale}

@[internal] def Separate (s t : HFinset I) := ★(Disjoint s t)

@[internal] def share (s : HFinset I) : ℝˢ := card s / (hcard I : ℝˢ)

theorem share_union {s t : HFinset I} (h : Separate s t) :
    share (s ∪ t) = share s + share t := by
  classical
  standardize with h
  rw [Finset.card_union_of_disjoint h,Nat.cast_add,add_div]

variable [fi : HFinite I]

@[trop_trigger share]
theorem share_bounds (s : HFinset I) : 0 ≤ share s ∧ share s ≤ 1 := by
  standardize with fi
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ s)
    (by positivity)⟩

private lemma rotate (s : HFinset I) :
    ∃ r : ℕˢ ⟶ᵢ HFinset I, ∀ n,
      (∃ t, card t = card s ∧ Separate (r n) t ∧ r (n+1) = r n ∪ t) ∨
      (∃ t, Separate (r n) t ∧ r n ∪ t = univ I ∧ Separate (r (n+1)) t ∧
        card (r (n+1) ∪ t) = card s) := by
  classical
  standardize with fi
  let := Fintype.ofFinite I
  have step (x : Finset I) : ∃ y,
      (∃ t : Finset I, t.card = s.card ∧ Disjoint x t ∧ y = x ∪ t) ∨
      (∃ t : Finset I, Disjoint x t ∧ x ∪ t = Finset.univ ∧ Disjoint y t ∧
        (y ∪ t).card = s.card) := by
    rcases le_total s.card xᶜ.card with h | h
    · obtain ⟨t,q,e⟩ := Finset.exists_subset_card_eq h
      exact ⟨_,.inl ⟨t,e,disjoint_compl_right.mono_right q,rfl⟩⟩
    · have h' : s.card - xᶜ.card ≤ x.card := by
        rw [Finset.card_compl]
        have := s.card_le_univ
        omega
      obtain ⟨y,q,e⟩ := Finset.exists_subset_card_eq h'
      have d : Disjoint y xᶜ := disjoint_compl_right.mono_left q
      exact ⟨y,.inr ⟨xᶜ,disjoint_compl_right,Finset.union_compl _,d,by
        rw [Finset.card_union_of_disjoint d,e,Nat.sub_add_cancel h]⟩⟩
  choose f h using step
  let r : ℕ → Finset I := Nat.rec ∅ (fun _ => f)
  exact ⟨r,fun n => h (r n)⟩

variable [ne : Nonempty I]

@[simp] theorem share_univ : share (univ I) = 1 := by
  standardize with fi ne
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,Finset.card_univ,div_self]
  positivity

/-- A legal bounded symmetric additive valuation is proportional to share. -/
theorem uniform {f : HFinset I → G.R} (l : Legal f)
    {B : G.R} (b : ∀ s, |f s| ≤ B)
    (symm : ∀ s t, card s = card t → f s = f t)
    (add : ∀ s t, Separate s t → f (s ∪ t) = f s + f t)
    (s : HFinset I) :
    f s = G.res (share s) * f (univ I) := by
  let d := fun x => f x - G.res (share x) * f (univ I)
  have legal_d : Legal d := by
    have : Legal (fun x : HFinset I => G.res (share x)) :=
      Scale.legal_res_of_mod (by legal) (fun x => by trop)
    unfold d; legal
  have one : d (univ I) = 0 := by simp [d]
  have sym x y (h : card x = card y) : d x = d y := by
    unfold d share; rw [symm x y h,h]
  have a x y (h : Separate x y) : d (x ∪ y) = d x + d y := by
    unfold d
    rw [add x y h,share_union h,Scale.res_add (by trop) (by trop)]
    ring
  obtain ⟨r,hr⟩ := rotate s
  apply sub_eq_zero.mp
  change d s = 0
  refine Legal.drift_eq_zero (f := fun n => d (r n)) (by legal) (B := B + B) ?_ ?_
  · intro n
    refine (abs_sub ..).trans (add_le_add (b _) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rtrop)).trans (b _)
  · intro n
    rcases hr n with ⟨t,c,h,e⟩ | ⟨t,h,e,g,c⟩
    · rw [e,a _ _ h,sym _ _ c]; ring
    · have p := a _ _ h
      rw [e,one] at p
      rw [← sym _ _ c,a _ _ g]
      linear_combination p

end HFinset
end OAI.NumberTheory.RankCircuits.NSA
