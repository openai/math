module

public import OAI.NumberTheory.Langlands.ED.EulerDefs
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Properties of domains and their completion -/

public section

namespace OAI.NumberTheory.Langlands.ED

variable {d : Type} {D D' : Set (Width d)} {W V : Width d}

theorem axis_eq_diag [DecidableEq d] (i : d) :
    axis i = Width.diag (Pi.single i 2) := by
  have h : axis i = (2 : ℚ) • Width.sq (Pi.single i 1 : d → GaussRat) := by
    unfold axis
    congr!
  rw [h, Width.sq_single_one, ← Width.diag_smul]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem IsDomain.univ : IsDomain (Set.univ : Set (Width d)) :=
  ⟨Set.univ_nonempty, fun _ _ _ _ => Set.mem_univ _⟩

theorem IsDomain.axis (h : IsDomain D) (hW : W ∈ D) (i : d) :
    W + axis i ∈ D := by
  classical
  rw [axis_eq_diag]
  apply h.add_diag hW
  intro j
  rw [Pi.single_apply]
  split <;> norm_num

theorem subset_completed : D ⊆ completed D := fun _ => Or.inl

theorem completed_mono (h : D ⊆ D') : completed D ⊆ completed D' := by
  rintro W (hW|⟨V,hV,p⟩)
  · exact .inl (h hW)
  · exact .inr ⟨V,h hV,p⟩

@[simp]
theorem completed_univ : completed (Set.univ : Set (Width d)) = Set.univ :=
  Set.univ_subset_iff.mp subset_completed

@[simp]
theorem completed_completed : completed (completed D) = completed D := by
  refine Set.Subset.antisymm ?_ subset_completed
  rintro W (h | ⟨V,hV,p⟩)
  · exact h
  right
  rcases hV with hV | ⟨U,hU,q⟩
  · exact ⟨V,hV,p⟩
  · exact ⟨U,hU,by simpa using p.add q⟩

theorem IsDomain.completed (h : IsDomain D) : IsDomain (completed D) where
  nonempty := h.nonempty.mono subset_completed
  add_diag := by
    rintro W (hW|⟨V,hV,p⟩) x hx
    · exact .inl (h.add_diag hW x hx)
    · exact .inr ⟨_, h.add_diag hV x hx, by simpa using p⟩

namespace Upper

theorem add (h : Upper D) (hW : W ∈ D) (hV : V.Nonneg) :
    W + V ∈ D := h.up hW (by simpa using hV)

theorem domain (h : Upper D) : IsDomain D where
  nonempty := h.nonempty
  add_diag _ hW x hx := h.add hW ((Width.nonneg_diag_iff x).mpr hx)

theorem completed_eq (h : Upper D) : completed D = D := by
  refine Set.Subset.antisymm ?_ subset_completed
  rintro W (hW | ⟨V,hV,p⟩)
  · exact hW
  · exact h.up hV p.nonneg

variable [Fintype d]

theorem univ : Upper (Set.univ : Set (Width d)) where
  nonempty := Set.univ_nonempty
  up _ _ _ _ := Set.mem_univ _
  down {W} _ := by
    classical
    refine ⟨W - 1, Set.mem_univ _, ?_⟩
    simpa using (Width.positive_one (d := d))

theorem strictUpper (hne : D.Nonempty) :
    Upper {W | ∃ V ∈ D, Width.Positive (W - V)} where
  nonempty := by
    classical
    obtain ⟨W,hW⟩ := hne
    exact ⟨W+1,W,hW,by simpa using (Width.positive_one (d := d))⟩
  up := by
    rintro W U ⟨V,hV,p⟩ q
    exact ⟨V,hV,by convert p.add_nonneg q using 1; abel⟩
  down := by
    rintro W ⟨V,hV,p⟩
    let H := (1/2 : ℚ) • (W - V)
    have hH : H.Positive := p.smul (by norm_num)
    refine ⟨V+H,⟨V,hV,by simpa using hH⟩,?_⟩
    convert hH using 1
    unfold H
    module

theorem above (V : Width d) : Upper {W | Width.Positive (W - V)} := by
  simpa using strictUpper (Set.singleton_nonempty V)

theorem of_down (hne : D.Nonempty) (h : ∀ W ∈ D, ∃ V ∈ D, Width.Positive (W - V)) :
    Upper (completed D) := by
  have e : completed D = {W | ∃ V ∈ D, Width.Positive (W - V)} := by
    ext W
    exact ⟨fun hw => hw.elim (h W) id, Or.inr⟩
  rw [e]
  exact strictUpper hne

end Upper
end OAI.NumberTheory.Langlands.ED
