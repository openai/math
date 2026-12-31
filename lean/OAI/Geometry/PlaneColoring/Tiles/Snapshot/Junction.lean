module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Paving

/-!
# Junctions
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

def Tri (f : Face) : Prop := Injective fun i => S.label (S.tile (f.vert i))

/-- Junctions, the tricolor triangles. -/
abbrev J := {f : Face // S.Tri f}

/-- Tile in the corner of a junction. -/
def region (j : S.J) (i) := S.tile (j.1.vert i)

/-- Token representing the stamp sampled at a corner of a junction. -/
def wit (j : S.J) (i) := S.rep j.1 i

/-- The three colors of a junction. -/
def colors (j : S.J) := Finset.univ.image fun i => S.label (S.region j i)

/-- Band darts. -/
abbrev D := S.J × Fin 3

abbrev src (d : S.D) := S.region d.1 d.2
abbrev tgt (d : S.D) := S.region d.1 (d.2+1)

theorem color_inj (j : S.J) : Injective fun i => S.label (S.region j i) := j.2

theorem colors_card (j) : (S.colors j).card = 3 := by
  rw [colors, Finset.card_image_of_injective _ (S.color_inj j)]
  exact Finset.card_fin _

theorem mem_colors (j a) : a ∈ S.colors j ↔ ∃ i, S.label (S.region j i) = a := by
  simp [colors]

theorem label_mem (j i) : S.label (S.region j i) ∈ S.colors j :=
  (S.mem_colors ..).mpr ⟨_,rfl⟩

theorem corner_inj (j : S.J) : Injective (S.region j) :=
  fun _ _ h => S.color_inj _ (congrArg _ h)

theorem carries_wit (j i) : S.Carries (S.region j i) (S.wit j i) := S.carries_rep ..

theorem wit_color (j i) : P.color (S.wit j i) = S.label (S.region j i) :=
  (S.carries_wit j i).color

theorem wit_mem (j i) : S.wit j i ∈ C.pal (S.site j.1) := S.rep_mem ..

theorem hasColors (j : S.J) : P.HasColors (C.pal (S.site j.1)) (S.colors j) := by
  intro a ha
  obtain ⟨i,rfl⟩ := (S.mem_colors ..).mp ha
  exact ⟨_,S.wit_mem ..,S.wit_color ..⟩

theorem wit_inj (j : S.J) : Injective (S.wit j) := by
  intro i r h
  apply S.color_inj j
  dsimp only
  rw [← S.wit_color, ← S.wit_color, h]

theorem wit_edge (j) {i r} (hne : i ≠ r) : P.Edge (S.wit j i) (S.wit j r) :=
  C.edge (S.wit_mem ..) (S.wit_mem ..) ((S.wit_inj _).ne hne)

theorem index_cases : ∀ i r : Fin 3, r = i ∨ r = i+1 ∨ r = i+2 := by decide

theorem next_ne : ∀ i : Fin 3, i ≠ i+1 := by decide
theorem prev_ne : ∀ i : Fin 3, i ≠ i+2 := by decide
theorem next_prev_ne : ∀ i : Fin 3, i+1 ≠ i+2 := by decide

theorem dart_ne (d : S.D) : S.label (S.src d) ≠ S.label (S.tgt d) :=
  (S.color_inj _).ne (next_ne _)

theorem dart_edge (d : S.D) : P.Edge (S.wit d.1 d.2) (S.wit d.1 (d.2+1)) :=
  S.wit_edge _ (next_ne _)

theorem wit_range (j : S.J) : range (S.wit j) = C.pal (S.site j.1) := by
  apply (C.pal_finite _).eq_of_subset_of_encard_le' (range_subset_iff.mpr (S.wit_mem j))
  rw [(S.wit_inj j).encard_range]
  simpa using C.card (S.site j.1)

theorem corner_unique {x} (hx : Corner C x) : ∃! j : S.J, S.site j.1 = x := by
  obtain ⟨f,⟨e,h⟩,hu⟩ := S.corner hx
  exact ⟨⟨f,h⟩, e, fun j hj => Subtype.ext (hu _ ⟨hj,j.2⟩)⟩

theorem corner_of_center {j i} (hc : S.Center (S.region j i)) : Corner C (S.site j.1) := by
  refine ⟨_, S.wit_mem .., (S.carries_wit j i).center_iff.mpr hc,
    _, S.wit_mem j (i+1), _, S.wit_mem j (i+2), ?_⟩
  simp only [S.wit_color]
  exact ⟨(S.color_inj j).ne (next_ne _), (S.color_inj j).ne (prev_ne _),
    (S.color_inj j).ne (next_prev_ne _)⟩

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
