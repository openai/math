module

public import OAI.Geometry.PlaneColoring.Pipes.Sample.KnotsSwitch

/-!
# Quiet ties of crowns

A quiet tie has at either end a change (by pointedness), between
singletons, such that their union isn't a blocker at the other end.
This is enough to prohibit sharing a diagonal.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Pipes.Score

open Cover

variable {H : Cover} [H.Good] [H.HasParity] (s : Score H)
  {x y : ℂ} {a : Ang}

private theorem quiet_outside (hx : H.Crown x) (h4 : (H.M x).card = 4)
    (hy : H.Crown y) (he : y = x+dir a) (hq : ¬ s.active x a) :
    (H.M x)ᶜ ⊆ H.M y ∧ ¬H.Blocker y (H.M x)ᶜ := by
  subst y
  have ne := s.ne_of_crown hy
  have sing (b : Bool) : ∃ c, c ∉ H.M x ∧ s.letter x a b = {c} :=
    (s.letter_mem x a b).singleton_or_blocker.resolve_right (fun h =>
      hq (.inl ⟨hx,ne,.inl ⟨b,h⟩⟩))
  obtain ⟨c,hc,e⟩ := sing false
  obtain ⟨d,hd,e'⟩ := sing true
  have n : c ≠ d := fun h => ne (by rw [e,e',h])

  have cc : (H.M x)ᶜ.card = 2 := by rw [Finset.card_compl,h4]; decide
  have eq : (H.M x)ᶜ = s.letter x a false ∪ s.letter x a true := by
    rw [Palette.eq_pair cc (Finset.mem_compl.mpr hc) (Finset.mem_compl.mpr hd) n,e,e']
    simp
  rw [eq]
  exact ⟨Finset.union_subset (s.letter_subset ..) (s.letter_subset ..),
    fun h => hq (.inl ⟨hx,ne,.inr h⟩)⟩

theorem active_if_split {k p} (sx : H.Split x k p)
    (hx : H.Crown x) (hy : H.Crown y) (h4 : (H.M y).card = 4)
    (he : y = x+dir a) (hk : k ⊆ H.M y) :
    s.active x a := by
  by_contra hq
  obtain ⟨_,h⟩ := s.quiet_outside hy h4 hx (a := a+3) (by simp [he])
    (by rwa [he,s.active_opposite])
  obtain ⟨sub,_⟩ := s.quiet_outside hx sx.four hy he hq
  have eq : (H.M y)ᶜ = p := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rw [Finset.mem_compl] at hc
      have hx : c ∈ H.M x := by
        by_contra hn
        exact hc (sub (Finset.mem_compl.mpr hn))
      exact (sx.mem.mp hx).resolve_left (fun h => hc (hk h))
    · rw [Finset.card_compl,h4,sx.cardP]; decide
  exact h (eq.symm ▸ sx.blocker)

end OAI.Geometry.PlaneColoring.Pipes.Score
