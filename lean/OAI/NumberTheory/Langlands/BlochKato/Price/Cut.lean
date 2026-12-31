module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Test supports and cutting profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} {s s' : Set I}

namespace Mark

theorem On.mono {m : Mark I} (h : m.On s) (hs : s ⊆ s') : m.On s' :=
  h.trans hs

theorem On.vanish {m : Mark I} (h : m.On s) {i : I} (hi : i ∉ s) : m i = 0 :=
  not_not.mp (fun hm => hi (h (Finsupp.mem_support_iff.mpr hm)))

end Mark

namespace Pencil

variable [Zero k] {P : Pencil k I}

theorem On.mono (h : P.On s) (hs : s ⊆ s') : P.On s' :=
  fun m hm => (h m hm).mono hs

def legs (P : Pencil k I) : Finset I :=
  P.support.biUnion Finsupp.support

theorem legs_subset : (P.legs : Set I) ⊆ s ↔ P.On s := by
  simp [legs, On, Mark.On]

theorem on_legs (P : Pencil k I) : P.On P.legs := legs_subset.mp (by rfl)

end Pencil

namespace Test

variable [Field k] {t : Test k I}

theorem On.mono (h : t.On s) (hs : s ⊆ s') : t.On s' :=
  ⟨h.1.mono hs, h.2.mono hs⟩

def legs (t : Test k I) : Finset I :=
  t.P.legs ∪ t.Q.legs

theorem legs_subset : (t.legs : Set I) ⊆ s ↔ t.On s := by
  simp [legs, Pencil.legs_subset, On]

theorem on_legs (t : Test k I) : t.On t.legs := legs_subset.mp (by rfl)

theorem on_univ (t : Test k I) : t.On Set.univ := legs_subset.mp (Set.subset_univ _)

theorem on_inter : t.On (s ∩ s') ↔ t.On s ∧ t.On s' := by
  simp [← legs_subset]

theorem On.exists_active (h : t.On s) (hs : s.Nonempty) :
    ∃ p, Active s p ∧ t.On p := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨insert i t.legs, ⟨by simp, ?_⟩, legs_subset.mp (by simp)⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset hi (legs_subset.mpr h)

end Test

namespace Profile

variable [Field k] {φ ψ : Profile k I} {t : Test k I}

theorem cut_of (h : t.On s) : φ.cut s t = φ t :=
  ite_eq_left h

theorem cut_missing (h : ¬ t.On s) : φ.cut s t = 0 :=
  ite_eq_right h

@[simp]
theorem cut_univ (φ : Profile k I) : φ.cut Set.univ = φ :=
  funext fun u => cut_of u.on_univ

theorem cut_cut (φ : Profile k I) (s s') : (φ.cut s).cut s' = φ.cut (s ∩ s') := by
  ext u
  by_cases hu : u.On s' <;> simp [cut, Test.on_inter, hu]

theorem cut_cut_of (φ : Profile k I) (h : s' ⊆ s) : (φ.cut s).cut s' = φ.cut s' := by
  rw [cut_cut, Set.inter_eq_self_of_subset_right h]

theorem cut_eq_iff : φ.cut s = φ ↔ ∀ t, ¬ t.On s → φ t = 0 := by
  simp [cut, funext_iff, eq_comm]

theorem cut_mono (h : φ ≤ ψ) (s) : φ.cut s ≤ ψ.cut s := by
  intro u
  by_cases hu : u.On s <;> simp [cut, hu, h u]

theorem cut_le (nn : 0 ≤ φ) (s) : φ.cut s ≤ φ := by
  intro u
  by_cases hu : u.On s <;> simp [cut, hu]
  exact nn u

theorem le_cut (h : φ.cut s = φ) (le : φ ≤ ψ) : φ ≤ ψ.cut s :=
  h ▸ cut_mono le s

theorem cut_nonneg (nn : 0 ≤ φ) (s) : 0 ≤ φ.cut s := by
  intro u
  change 0 ≤ _
  by_cases hu : u.On s
  · rw [cut_of hu]; exact nn u
  · rw [cut_missing hu]

end Profile

namespace Room

variable [NormedField k] [IsUltrametricDist k]

theorem profile_nonneg (C : Room k s) : 0 ≤ C.profile := by
  intro t
  change 0 ≤ ite _ _ _
  split
  · exact Real.iSup_nonneg fun _ => div_nonneg (C.charge.nn _) (C.charge.nn _)
  · exact le_rfl

theorem profile_cut (C : Room k s) : C.profile.cut s = C.profile :=
  Profile.cut_eq_iff.mpr fun _ h => ite_eq_right h

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
