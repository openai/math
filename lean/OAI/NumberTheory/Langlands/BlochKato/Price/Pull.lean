module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Mark.PullMarks

/-!
# Pulling profiles

Finite test placement expands at coincident sites by grouping
the assigned marks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I J : Type} [Field k] {s : Set I} {t : Set J}

namespace Pencil

variable (P : Pencil k I) (f : I → J)

def push : Pencil k J :=
  Finsupp.mapDomain (Mark.group P.legs f) P

lemma push_inj : Set.InjOn (Mark.group P.legs f) (P.support : Set (Mark I)) :=
  fun _ hm _ hn => Mark.group_inj (P.on_legs _ hm) (P.on_legs _ hn)

lemma support_push :
    (P.push f).support = P.support.image (Mark.group P.legs f) :=
  Finsupp.mapDomain_support_of_injOn P (P.push_inj f)

lemma push_group {m : Mark I} (hm : m ∈ P.support) :
    P.push f (m.group P.legs f) = P m :=
  Finsupp.mapDomain_apply' _ P (by rfl) (P.push_inj f) hm

lemma push_id : P.push id = P :=
  (Finsupp.mapDomain_congr (g := id) (fun m h => Mark.group_id (P.on_legs m h))).trans
    Finsupp.mapDomain_id

variable {P f}

lemma push_congr (hp : P.On s) {g} (h : Set.EqOn f g s) : P.push f = P.push g :=
  Finsupp.mapDomain_congr fun m _ => m.group_congr (h.mono (legs_subset.mpr hp))

lemma push_on : (P.push f).On t ↔ P.On (f ⁻¹' t) := by
  rw [On, P.support_push, Finset.forall_mem_image]
  exact forall₂_congr fun _ hm => Mark.group_on (P.on_legs _ hm)

private lemma space_le {A : Submodule k (Coeff k)} (h : ∀ m ∈ P.support, P m ∈ A) :
    P.space ≤ A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  by_cases hm : P m = 0
  · rw [hm]
    exact A.zero_mem
  exact h m (Finsupp.mem_support_iff.mpr hm)

lemma space_push : (P.push f).space = P.space := by
  apply le_antisymm
  · apply space_le
    rw [P.support_push, Finset.forall_mem_image]
    intro m hm
    rw [P.push_group f hm]
    exact Submodule.subset_span (Set.mem_range_self _)
  · apply space_le
    intro m hm
    rw [← P.push_group f hm]
    exact Submodule.subset_span (Set.mem_range_self _)

end Pencil

namespace Test

def push (u : Test k I) (f : I → J) : Test k J :=
  ⟨u.P.push f, u.Q.push f, by simpa only [Pencil.space_push] using u.spans⟩

lemma push_id (u : Test k I) : u.push id = u := by
  simp [push, Pencil.push_id]

variable {u : Test k I} {f : I → J}

lemma push_congr (hu : u.On s) {g} (h : Set.EqOn f g s) : u.push f = u.push g := by
  simp [push, Pencil.push_congr hu.1 h, Pencil.push_congr hu.2 h]

lemma push_on : (u.push f).On t ↔ u.On (f ⁻¹' t) :=
  and_congr Pencil.push_on Pencil.push_on

end Test

namespace Profile

/-- Pullback profile: positions may coincide; group all legs there. -/
def pull (φ : Profile k J) (f : I → J) : Profile k I :=
  fun u => φ (u.push f)

@[simp]
theorem pull_id (φ : Profile k J) : φ.pull id = φ := by
  ext
  simp [pull, Test.push_id]

theorem pull_congr (φ : Profile k J) {f g : I → J} (h : Set.EqOn f g s) :
    (φ.pull f).cut s = (φ.pull g).cut s := by
  ext u
  by_cases hu : u.On s
  · rw [cut_of hu, cut_of hu, pull, pull, Test.push_congr hu h]
  · rw [cut_missing hu, cut_missing hu]

theorem cut_pull (φ : Profile k J) (t) (f : I → J) :
    (φ.cut t).pull f = (φ.pull f).cut (f ⁻¹' t) := by
  ext
  simp [cut, pull, Test.push_on]

theorem pull_mono {φ ψ : Profile k J} (le : φ ≤ ψ) (f : I → J) :
    φ.pull f ≤ ψ.pull f :=
  fun _ => le _

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
