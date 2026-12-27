module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene

/-!
# Simplex conventions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι : Type*} [LinearOrder ι]
variable {K L : Finset ι} {s t : Faces K} {i j k : ι}

/-- Simplex with vertices in degree zero. -/
abbrev fan (K : Finset ι) : Cell (Faces K) := (simplex K).offset (-1)

lemma fan_deg (s : Faces K) :
    (fan K).deg s = s.val.card - (1 : ℤ) := rfl

lemma fan_deg_nonneg (s : Faces K) : 0 ≤ (fan K).deg s := by
  rw [fan_deg]; have := s.property.2.card_pos; omega

lemma fan_deg_lt (s : Faces K) : (fan K).deg s < (K.card : ℤ) := by
  rw [fan_deg]; have := Finset.card_le_card s.property.1; omega

lemma fan_deg_mono : Monotone (fan K).deg := by
  intro s t u
  rw [fan_deg, fan_deg]
  exact sub_le_sub_right (by exact_mod_cast Finset.card_le_card u) _

abbrev subfan (u : L ⊆ K) : Cell.FaceMap (fan L) (fan K) :=
  (simplexFaceMap u).offset (-1)

def vertex (hi : i ∈ K) : Faces K :=
  ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty _⟩

omit [LinearOrder ι] in
@[simp] lemma vertex_val (hi : i ∈ K) : (vertex hi).val = {i} := rfl

lemma vertex_deg (hi : i ∈ K) : (fan K).deg (vertex hi) = 0 := by simp

/-- Last vertex of a face. -/
def apex (s : Faces K) : ι := s.val.max' s.property.2

/-- Predecessors of the last vertex within the face. -/
def fringe (s : Faces K) : Finset ι := s.val.erase (apex s)

/-- Edges forming the predecessor star. -/
def rays (s : Faces K) : List (Edge ι) := arms (fringe s) (apex s)

lemma apex_mem (s : Faces K) : apex s ∈ s.val := Finset.max'_mem ..

lemma apex_in (s : Faces K) : apex s ∈ K := s.property.1 (apex_mem s)

lemma le_apex (hi : i ∈ s.val) : i ≤ apex s := Finset.le_max' _ _ hi

lemma apex_mono : Monotone (apex (K := K)) := fun s _ h => le_apex (h (apex_mem s))

omit [LinearOrder ι] in
lemma vertex_le (hi : i ∈ K) (s : Faces K) :
    vertex hi ≤ s ↔ i ∈ s.val :=
  Finset.singleton_subset_iff

lemma vertex_eq (s : Faces K) (h : (fan K).deg s = 0) :
    vertex (apex_in s) = s := by
  rw [fan_deg] at h
  refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)
  · exact (vertex_le ..).mpr (apex_mem s)
  · rw [vertex_val, Finset.card_singleton]; omega

lemma mem_fringe : i ∈ fringe s ↔ i ∈ s.val ∧ i < apex s :=
  Finset.mem_erase.trans
    ⟨fun ⟨n,m⟩ => ⟨m,(le_apex m).lt_of_ne n⟩, fun ⟨m,l⟩ => ⟨l.ne,m⟩⟩

lemma fringe_in (s : Faces K) : fringe s ⊆ K := fun _ hi =>
  s.property.1 (mem_fringe.mp hi).1

lemma mem_rays {e} : e ∈ rays s ↔ e.1 ∈ fringe s ∧ e.2 = apex s := mem_arms

lemma forest_rays (s : Faces K) : Forest (rays s) := forest_arms ..

lemma outside_rays (d : Disjoint L K) (s : Faces K) : Outside L (rays s) :=
  ⟨forest_rays s, fun _ he =>
    Finset.disjoint_right.mp d (fringe_in s (mem_rays.mp he).1)⟩

@[simp] lemma apex_vertex (hi : i ∈ K) : apex (vertex hi) = i := by simp [apex]
@[simp] lemma fringe_vertex (hi : i ∈ K) : fringe (vertex hi) = ∅ := by simp [fringe]
@[simp] lemma rays_vertex (hi : i ∈ K) : rays (vertex hi) = [] := by simp [rays, arms]

lemma fringe_empty (s : Faces K) (h : (fan K).deg s = 0) : fringe s = ∅ := by
  rw [← vertex_eq s h, fringe_vertex]
lemma rays_empty (s : Faces K) (h : (fan K).deg s = 0) : rays s = [] := by
  rw [← vertex_eq s h, rays_vertex]

lemma fringe_card (s : Faces K) : ((fringe s).card : ℤ) = (fan K).deg s := by
  rw [fringe, Finset.card_erase_of_mem (apex_mem s), fan_deg]
  have := s.property.2.card_pos
  omega

lemma apex_subfan (u : L ⊆ K) (s : Faces L) : apex (subfan u s) = apex s := rfl
lemma fringe_subfan (u : L ⊆ K) (s : Faces L) : fringe (subfan u s) = fringe s := rfl
lemma rays_subfan (u : L ⊆ K) (s : Faces L) : rays (subfan u s) = rays s := rfl

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
