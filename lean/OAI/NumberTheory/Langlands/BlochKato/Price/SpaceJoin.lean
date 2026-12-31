module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceDuplicate

/-!
# Joining spaces along arbitrary tuples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Profile.Space

open Sum

variable {k I J : Type} [NormedField k] [IsUltrametricDist k] [PhaseAPI] [DuplicateAPI]
    {φ : Profile k I} {s : Set I}

/-- Relabelling and joining. For joining, work on the disjoint
union plus fresh positions indexed by A. Make copies there
of the desired tuples on each side. Amalgamate at those copies. -/
theorem makeAtlas (h : φ.Space s) : φ.Atlas s where
  pull_cut := h.pull_cut
  comp := h.occurs.comp
  zero := DuplicateAPI.zero h
  join {J ψ t} h' {A} _ f g hf hg eq := by
    let L := (I ⊕ J) ⊕ A
    let m : A → L := inr
    let l : I → L := inl ∘ inl
    let r : J → L := inl ∘ inr
    let X := l '' s ∪ Set.range m
    let Y := r '' t ∪ Set.range m
    have xm : Set.range m ⊆ X := Set.subset_union_right
    have ym : Set.range m ⊆ Y := Set.subset_union_right
    have xy : X ∩ Y = Set.range m := by
      refine Set.Subset.antisymm ?_ (Set.subset_inter xm ym)
      rintro z ⟨(⟨i, _, rfl⟩ | hz), hy⟩
      · obtain (⟨_, _, e⟩ | e) := hy
        · cases e
        exact e
      exact hz
    -- the two spaces with extra copies
    let a₀ : A := Classical.ofNonempty
    let P : L → I := Sum.elim (Sum.elim id (fun _ => f a₀)) f
    let Q : L → J := Sum.elim (Sum.elim (fun _ => g a₀) id) g
    have pm : Set.MapsTo P X s := by
      rintro _ (⟨_, hi, rfl⟩ | ⟨_, rfl⟩)
      · exact hi
      · exact hf _
    have qm : Set.MapsTo Q Y t := by
      rintro _ (⟨_, hj, rfl⟩ | ⟨_, rfl⟩)
      · exact hj
      · exact hg _
    have ne := Set.range_nonempty m
    have xp := h.pull_cut pm (ne.mono xm)
    have yq := h'.pull_cut qm (ne.mono ym)
    let k' : L → A := Sum.elim (fun _ => a₀) id
    have ep : Set.EqOn P (f ∘ k') (Set.range m) := by rintro _ ⟨_, rfl⟩; rfl
    have eq' : Set.EqOn Q (g ∘ k') (Set.range m) := by rintro _ ⟨_, rfl⟩; rfl
    obtain ⟨θ, hθ, eX, eY, _⟩ := xp.joint yq (xy.symm ▸ ne) (by
      rw [xy, cut_cut_of _ xm, cut_cut_of _ ym, pull_congr _ ep, pull_congr _ eq',
        ← h.occurs.comp, ← h'.occurs.comp, eq])
    -- return to final label set
    let W := inl '' s ∪ inr '' t
    have res : Set.MapsTo inl W (X ∪ Y) := by
      rintro _ (⟨_, hi, rfl⟩ | ⟨_, hj, rfl⟩)
      · exact .inl (.inl ⟨_, hi, rfl⟩)
      · exact .inr (.inl ⟨_, hj, rfl⟩)
    have lmap : Set.MapsTo l s X := fun _ hi => .inl ⟨_, hi, rfl⟩
    have rmap : Set.MapsTo r t Y := fun _ hj => .inl ⟨_, hj, rfl⟩
    refine ⟨_, hθ.pull_cut res ((h.nonempty.image inl).mono Set.subset_union_left), ?_, ?_, ?_⟩
    · rw [cut_pull, hθ.occurs.comp, show inl ⁻¹' W = s by ext; simp [W]]
      change (θ.pull l).cut s = φ
      rw [← cut_pull_cut θ lmap, eX, cut_pull_cut _ lmap,
        h.occurs.comp, show P ∘ l = id from rfl, pull_id, h.cut]
    · rw [cut_pull, hθ.occurs.comp, show inr ⁻¹' W = t by ext; simp [W]]
      change (θ.pull r).cut t = ψ
      rw [← cut_pull_cut θ rmap, eY, cut_pull_cut _ rmap,
        h'.occurs.comp, show Q ∘ r = id from rfl, pull_id, h'.cut]
    · intro a
      rw [cut_dist _ (show inl (f a) ∈ W from .inl ⟨_, hf _, rfl⟩)
        (show inr (g a) ∈ W from .inr ⟨_, hg _, rfl⟩), pull_dist]
      have lx := lmap (hf a)
      have ry := rmap (hg a)
      have mx := xm (Set.mem_range_self a)
      have my := ym (Set.mem_range_self a)
      have lm : θ.dist (l (f a)) (m a) = 0 := by
        rw [← cut_dist θ lx mx, eX, cut_dist _ lx mx, pull_dist]
        exact h.geo.dist_self (hf a)
      have mr : θ.dist (m a) (r (g a)) = 0 := by
        rw [← cut_dist θ my ry, eY, cut_dist _ my ry, pull_dist]
        exact h'.geo.dist_self (hg a)
      have tri := hθ.geo.triangle (.inl lx) (.inl mx) (.inr ry)
      rw [lm, mr, add_zero] at tri
      exact le_antisymm tri (hθ.geo.dist_nonneg (.inl lx) (.inr ry))

end Profile.Space

theorem space_of_phase [PhaseAPI] [DuplicateAPI] : SpaceAPI where
  atlas := Profile.Space.makeAtlas

end OAI.NumberTheory.Langlands.BlochKato.Price
