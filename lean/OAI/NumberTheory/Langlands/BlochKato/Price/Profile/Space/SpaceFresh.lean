module

public import OAI.NumberTheory.Langlands.SpaceAlong

/-!
# Place a tuple at fresh positions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
open Sum

namespace Profile.Space

variable {k I A B : Type} [NormedField k] [IsUltrametricDist k] [SpaceAPI]
  {s : Set I} {φ : Profile k I}

/-- Enlarge a phase space, placing a desired tuple (over an old tuple)
at fresh positions. -/
theorem fresh [Nonempty A] (h : φ.Space s)
    (x : A → I) (hx : ∀ i, x i ∈ s)
    (ψ : Profile k (A ⊕ B)) (g : ψ.Space Set.univ)
    (eq : φ.pull x = ψ.pull inl)
    (y : B → I) (inj : Function.Injective y) (fresh : ∀ i, y i ∉ s) :
    ∃ θ : Profile k I,
      θ.Space (s ∪ Set.range y) ∧ φ ≤ θ ∧ θ.pull (Sum.elim x y) = ψ := by
  obtain ⟨ξ, t, left, right, zero⟩ :=
    h.atlas.join g x inl hx (fun _ => Set.mem_univ _) eq
  let u : Set (I ⊕ (A ⊕ B)) := inl '' s ∪ inr '' Set.univ
  have r_mem (z) : inr z ∈ u := .inr ⟨z, trivial, rfl⟩
  let f : I → I ⊕ (A ⊕ B) := Function.extend y (fun b => inr (inr b)) inl
  have fx : Set.EqOn f inl s := by
    intro a ha
    exact Function.extend_apply' _ _ _ (by rintro ⟨b, rfl⟩; exact fresh b ha)
  have fy (b) : f (y b) = inr (inr b) := inj.extend_apply _ _ b
  have maps : Set.MapsTo f (s ∪ Set.range y) u := by
    rintro i (hi | ⟨b, rfl⟩)
    · rw [fx hi]
      exact .inl ⟨i, hi, rfl⟩
    · rw [fy]
      exact r_mem _
  have sub := Set.subset_union_left (s := s) (t := Set.range y)
  have space := t.atlas.pull_cut maps (h.nonempty.mono sub)
  refine ⟨_, space, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (Profile.cut_le space.nn s)
    rw [Profile.cut_cut_of _ sub, Profile.pull_congr _ fx, left, h.cut]
  · have mem (z) : Sum.elim x y z ∈ s ∪ Set.range y := by
      cases z with
      | inl a => exact .inl (hx a)
      | inr b => exact .inr ⟨b, rfl⟩
    rw [t.tuple_face f mem, ← right]
    refine t.tuple_eq (fun z => maps (mem z)) r_mem ?_
    rintro (a|b)
    · simp only [Function.comp_apply, elim_inl, fx (hx a)]
      exact zero a
    · simp only [Function.comp_apply, elim_inr, fy]
      exact t.geo.dist_self (r_mem _)

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
