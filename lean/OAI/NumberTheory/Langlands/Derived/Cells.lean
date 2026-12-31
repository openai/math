module

public import OAI.NumberTheory.Langlands.Derived.Presentation
public import OAI.NumberTheory.Langlands.ConcreteBasic
public import OAI.NumberTheory.Langlands.IsAbelian

/-! Abelian-category helper lemmas. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}}

variable [Abel A] {X Y Z : A}

lemma ker {p : Mor X Y} (hp : p.Epic) : ∃ (K : A) (u : Mor K X), ShortA u p :=
  ⟨_, p.ker.incl, shortA_iff.mpr ⟨p.ker.incl_monic, p.exact_ker, hp⟩⟩

lemma coker {u : Mor X Y} (hu : u.Monic) : ∃ (Z : A) (p : Mor Y Z), ShortA u p :=
  ⟨_, u.range.proj, shortA_iff.mpr ⟨hu, u.exact_range, u.range.proj_epic⟩⟩

lemma cover {p : Mor Y Z} (hp : p.Epic) (f : Mor X Z) :
    ∃ (T : A) (q : Mor T X) (g : Mor T Y), q.Epic ∧ q ≫ₐ f = g ≫ₐ p := by
  let v : Mor (bip X Y) Z := (bip.fst ≫ₐ f) - (bip.snd ≫ₐ p)
  refine ⟨_, v.ker.incl ≫ₐ bip.fst, v.ker.incl ≫ₐ bip.snd, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hp (f x)
    have h : v (bip.pair x y) = 0 := by simp [v, hy]
    obtain ⟨t, ht⟩ := v.exact_ker.exists_of_eq_zero h
    exact ⟨t, by simp [ht]⟩
  · rw [Mor.seq_assoc, Mor.seq_assoc, ← sub_eq_zero, ← Mor.seq_sub]
    exact v.ker_incl_seq

end OAI.NumberTheory.Langlands.Derived
