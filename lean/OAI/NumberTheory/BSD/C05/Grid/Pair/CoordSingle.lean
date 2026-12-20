module

public import OAI.NumberTheory.BSD.C04.Face.Basic
public import OAI.NumberTheory.BSD.C04.ColSq

/-!
# Coordinate faces

`Face.coord t` fixes the axes with positive thickness t, using walls on the
axis columns, label zero. `DFace.coord` for the two-color version.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

namespace Wall

variable {ι κ : Type*}

/-- Coordinate wall at axis i, label 0. -/
def coord (i : ι) : Wall ι := (Col.axis i).wall 0

@[simp] theorem support_coord (i : ι) : (coord i).support = {i} := by
  simp [coord, Col.support_axis]

theorem coord_injective : Function.Injective (coord (ι := ι)) :=
  fun _ _ h => by simpa using congrArg support h

@[simp] theorem coord_inj {i j : ι} : coord i = coord j ↔ i = j :=
  coord_injective.eq_iff

def coordEmb : ι ↪ Wall ι := ⟨coord, coord_injective⟩

@[simp] theorem coordEmb_apply (i : ι) : coordEmb i = coord i := rfl

theorem col_coord (i : ι) : (coord i).col.Parallel (Col.axis i) :=
  col_parallel ..

theorem pad_coord (i : ι) (e : ι ↪ κ) : (coord i).pad e = coord (e i) := by
  simp [coord, pad_wall, Col.pad_axis]

theorem sq_coord (i : ι) (R : Type*) [Ring R] [StarRing R] :
    (coord i).sq R = (Col.axis i).sq R := rfl

theorem coord_indep [Finite ι] :
    LinearIndependent ℚ (fun i : ι => (coord i).col.vec ℚ) := by
  let := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro t h i
  have hi := congrFun h i
  rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
  · rcases col_coord i with e|e <;> simpa [e] using hi
  · intro j _ hji
    rcases col_coord j with e|e <;> simp [e, Col.axis_of_ne hji.symm]
  · simp

end Wall

namespace Face

variable {ι R : Type*} [Finite ι] [Zero R] [LinearOrder R]

/-- The coordinate face fixing axes of positive thickness. -/
def coord (t : ι → R) : Face ι R where
  thick := Finsupp.embDomain Wall.coordEmb
    (Finsupp.equivFunOnFinite.symm fun i => max 0 (t i))
  nonneg w := by
    by_cases h : w ∈ Set.range Wall.coordEmb
    · obtain ⟨i, rfl⟩ := h
      rw [Finsupp.embDomain_apply_self]; simp
    · rw [Finsupp.embDomain_of_notMem_range Wall.coordEmb _ _ h]
  indep := by
    have h : LinearIndepOn ℚ (fun w : Wall ι => w.col.vec ℚ) (Set.range Wall.coordEmb) :=
      (linearIndepOn_range_iff Wall.coordEmb.injective (fun w => w.col.vec ℚ)).mpr Wall.coord_indep
    apply h.mono
    rw [Finsupp.support_embDomain, Finset.coe_map]
    exact Set.image_subset_range _ _

@[simp] theorem thick_coord (t : ι → R) (i) :
    (coord t).thick (.coord i) = max 0 (t i) := by
  change (Finsupp.embDomain Wall.coordEmb _) (Wall.coordEmb i) = _
  rw [Finsupp.embDomain_apply_self]; simp

theorem thick_coord_out (t : ι → R) {w} (h : w ∉ Set.range Wall.coord) :
    (coord t).thick w = 0 :=
  Finsupp.embDomain_of_notMem_range Wall.coordEmb _ _ h

@[simp] theorem coord_mem_coord (t : ι → R) (i) :
    Wall.coord i ∈ (coord t).support ↔ 0 < t i := by
  simp [mem_support]

theorem mem_support_coord (t : ι → R) (w) :
    w ∈ (coord t).support ↔ ∃ i, 0 < t i ∧ Wall.coord i = w := by
  constructor
  · intro hw
    have : w ∈ Set.range Wall.coord := by
      by_contra hn
      exact mem_support.mp hw (thick_coord_out _ hn)
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, (coord_mem_coord ..).mp hw, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (coord_mem_coord ..).mpr hi

theorem support_coord [Fintype ι] (t : ι → R) :
    (coord t).support = (Finset.univ.filter (fun i => 0 < t i)).map Wall.coordEmb := by
  ext w
  simp [mem_support_coord]

theorem dim_coord (t : ι → R) :
    (coord t).dim = Nat.card {i // t i ≤ 0} := by
  let := Fintype.ofFinite ι
  rw [dim, support_coord, Finset.card_map, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => 0 < t i)
  simp only [not_lt, Finset.card_univ] at h
  omega

@[simp] theorem coord_zero : coord (0 : ι → R) = ⊥ := by
  let := Fintype.ofFinite ι
  exact eq_bottom (by simp [support_coord])

@[simp] theorem free_coord (t : ι → R) (i) :
    (coord t).Free (.coord i) ↔ t i ≤ 0 := by
  refine ⟨fun h => not_lt.mp (fun ht => h.notMem ((coord_mem_coord ..).mpr ht)), fun hi => ?_⟩
  -- Use independence on all coordinates.
  let w := Wall.coord i
  have hn : w ∉ (coord t).support := by simp [w, hi]
  have h : LinearIndepOn ℚ (fun w : Wall ι => w.col.vec ℚ) (Set.range Wall.coord) :=
    (linearIndepOn_range_iff Wall.coord_injective (fun w => w.col.vec ℚ)).mpr Wall.coord_indep
  exact ((linearIndepOn_insert hn).mp
    (h.mono (Set.insert_subset_iff.mpr ⟨⟨i, rfl⟩, by
      intro u hu
      obtain ⟨j, _, rfl⟩ := (mem_support_coord ..).mp hu
      exact ⟨j, rfl⟩⟩))).2

theorem coord_le_coord {s t : ι → R}
    (h : ∀ i, 0 < s i → 0 < t i ∧ t i ≤ s i) : coord s ≤ coord t := by
  rw [le_def]
  constructor
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := (mem_support_coord ..).mp hw
    exact (coord_mem_coord ..).mpr (h i hi).1
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := (mem_support_coord ..).mp hw
    rw [thick_coord, thick_coord]
    exact max_le_max le_rfl (h i hi).2

theorem coord_subset_coord {s t : ι → R}
    (h : ∀ i, 0 < s i → t i = s i) : (coord s).Subset (coord t) := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := (mem_support_coord ..).mp hw
  rw [thick_coord, thick_coord, h i hi]

theorem coord_eq_coord {s t : ι → R} (h : ∀ i, max 0 (s i) = max 0 (t i)) :
    coord s = coord t := by
  ext w
  by_cases hw : w ∈ Set.range Wall.coord
  · obtain ⟨i, rfl⟩ := hw
    rw [thick_coord, thick_coord, h]
  · rw [thick_coord_out _ hw, thick_coord_out _ hw]

theorem erase_coord {s t : ι → R} {i} (hi : t i ≤ 0) (h : ∀ j, j ≠ i → s j = t j) :
    (coord s).erase (.coord i) = coord t := by
  ext w
  by_cases hw : w ∈ Set.range Wall.coord
  · obtain ⟨j, rfl⟩ := hw
    by_cases e : j = i
    · subst j; rw [erase_self, thick_coord, max_eq_left hi]
    · rw [erase_of_ne _ (Wall.coord_injective.ne e), thick_coord, thick_coord, h _ e]
  · rw [erase_of_ne _ (by rintro rfl; exact hw ⟨_, rfl⟩), thick_coord_out _ hw, thick_coord_out _ hw]

theorem add_coord {s t : ι → R} {i} (hi : s i ≤ 0) (ht : 0 ≤ t i)
    (h : ∀ j, j ≠ i → t j = s j) :
    (coord s).add (.coord i) (t i) = coord t := by
  rw [← erase_coord hi h]
  simpa [max_eq_right ht] using add_erase (coord t) (.coord i)

end Face

end OAI.NumberTheory.BSD
