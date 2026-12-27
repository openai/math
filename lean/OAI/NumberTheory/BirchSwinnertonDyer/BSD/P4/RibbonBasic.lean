module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3.Stars

/-- A star with coefficient and base poles. See `Good` for admissibility. -/
@[ext]
structure Ribbon where
  star : AStar
  base : ℝ → Pole
  coeff : Wrd Unit
  scale : ℝ := 1

namespace Ribbon

variable (r : Ribbon)

/-- Leaves. -/
def leaves : Finset ℝ := r.star.face.erase r.star.root

/-- Base width on an axis. -/
def width (i : ℝ) : ℝ := (r.base i).width

/-- Coefficient word on axes ℝ. -/
@[instance_reducible]
def word : Wrd ℝ := r.coeff.reaxis fun _ => r.star.root

/-- Footprint: axes of the star, or not nominal. -/
def live (d : Pole) : Set ℝ := {i | i ∈ r.star.face ∨ r.base i ≠ d}

open Classical in
/-- Finite footprint (junk default for ribbons with infinite footprint). -/
def support (d : Pole) : Finset ℝ :=
  if h : (r.live d).Finite then h.toFinset else ∅


/-- Validity with nominal pole `d`, allowed axes `s`. -/
structure Good (d : Pole) (s : Set ℝ) : Prop where
  finite : (r.live d).Finite
  subset : r.live d ⊆ s
  arithmetic : r.star.Arithmetic
  spectator : ∀ i, i ∉ r.star.face → 0 ≤ r.width i
  pos : 0 < r.scale

/-- Leaf widths are precisely the leaf masses. -/
def Critical : Prop :=
  ∀ i ∈ r.leaves, r.width i = (r.star.spoke i).mass

/-- Nonnegative widths away from the root. -/
def Passive : Prop :=
  ∀ i, i ≠ r.star.root → 0 ≤ r.width i

variable {d : Pole} {s : Set ℝ} {i : ℝ}

@[simp] lemma mem_leaves : i ∈ r.leaves ↔ r.star.Leaf i := by
  simp [leaves, Aster.Leaf, and_comm]

@[simp] lemma insert_leaves : insert r.star.root r.leaves = r.star.face :=
  Finset.insert_erase r.star.root_mem

lemma mem_live : i ∈ r.live d ↔ i ∈ r.star.face ∨ r.base i ≠ d := Iff.rfl

lemma face_live (d : Pole) : (r.star.face : Set ℝ) ⊆ r.live d := fun _ => Or.inl

lemma root_live (d : Pole) : r.star.root ∈ r.live d := Or.inl r.star.root_mem

lemma axes_word : r.word.axes ⊆ {r.star.root} := by
  rw [word, WW.axes_reaxis]; simp

variable {r}

lemma Good.coe_support (h : r.Good d s) : (r.support d : Set ℝ) = r.live d := by
  simp [support, h.finite]

lemma Good.mem_support (h : r.Good d s) : i ∈ r.support d ↔ i ∈ r.live d :=
  Set.ext_iff.mp h.coe_support i


lemma Good.face_support (h : r.Good d s) : r.star.face ⊆ r.support d :=
  fun _ hi => h.mem_support.mpr (Or.inl hi)

lemma Good.outside_support (h : r.Good d s) (hi : i ∉ r.support d) : r.base i = d :=
  by_contradiction fun e => hi (h.mem_support.mpr (Or.inr e))

lemma Good.spoke (h : r.Good d s) (hi : i ∈ r.leaves) : (r.star.spoke i).Valid :=
  h.arithmetic i ((r.mem_leaves).mp hi)

lemma Good.passive (h : r.Good d s) (hw : ∀ i ∈ r.leaves, 0 ≤ r.width i) : r.Passive := by
  intro i hi
  by_cases e : i ∈ r.star.face
  · exact hw i (r.mem_leaves.mpr ⟨e, hi⟩)
  · exact h.spectator i e

lemma Critical.passive (hc : r.Critical) (h : r.Good d s) : r.Passive :=
  h.passive fun i hi => (hc i hi).symm ▸ Spoke.mass_nonneg _

lemma Good.of (h : r.Good d s) {r' : Ribbon} (a : r'.live d ⊆ r.live d)
    (w : r'.star.Arithmetic) (sp : ∀ i, i ∉ r'.star.face → 0 ≤ r'.width i)
    (pos : 0 < r'.scale) :
    r'.Good d s :=
  ⟨h.finite.subset a, a.trans h.subset, w, sp, pos⟩

lemma Good.of_base (h : r.Good d s) {b : ℝ → Pole}
    (hb : ∀ i, i ∉ r.star.face → b i = r.base i) :
    ({ r with base := b } : Ribbon).Good d s := by
  refine h.of ?_ h.arithmetic ?_ h.pos
  · intro i; simp only [mem_live]; by_cases e : i ∈ r.star.face <;> simp [e, hb]

  · intro i hi
    simpa [width, hb i hi] using h.spectator i hi

lemma Good.coeff (h : r.Good d s) (w : Wrd Unit) :
    ({ r with coeff := w } : Ribbon).Good d s :=
  h.of (by exact Set.Subset.rfl) h.arithmetic h.spectator h.pos

lemma good_nominal (hd : 0 ≤ d.width) (A : AStar) (a : (A.face : Set ℝ) ⊆ s)
    (ha : A.Arithmetic) (w : Wrd Unit) {z : ℝ} (hz : 0 < z) :
    Good ⟨A, fun _ => d, w, z⟩ d s := by
  have l : live ⟨A, fun _ => d, w, z⟩ d = (A.face : Set ℝ) := by ext; simp [mem_live]
  exact ⟨l ▸ A.face.finite_toSet, l ▸ a, ha, fun _ _ => hd, hz⟩

variable (r)

open Classical in
/-- Keep just the spokes in `s`; underlying windows, coefficient and bases untouched. -/
@[instance_reducible]
def keep (s : Set ℝ) : Ribbon :=
  { r with
    star := { r.star with
      face := r.star.face.filter fun i => i = r.star.root ∨ i ∈ s
      root_mem := Finset.mem_filter.mpr ⟨r.star.root_mem, Or.inl rfl⟩ } }

@[simp] abbrev omitLeaf (i : ℝ) : Ribbon := r.keep {x | x ≠ i}

@[simp] abbrev rectangle : Ribbon := r.keep ∅


section
open Classical
variable (t : Set ℝ)

@[simp] lemma mem_face_keep : i ∈ (r.keep t).star.face ↔
    i ∈ r.star.face ∧ (i = r.star.root ∨ i ∈ t) := Finset.mem_filter

@[simp] lemma root_keep : (r.keep t).star.root = r.star.root := rfl

@[simp] lemma wind_keep : (r.keep t).star.wind = r.star.wind := rfl

@[simp] lemma spoke_keep : (r.keep t).star.spoke = r.star.spoke := rfl

@[simp] lemma base_keep : (r.keep t).base = r.base := rfl

@[simp] lemma coeff_keep : (r.keep t).coeff = r.coeff := rfl

@[simp] lemma scale_keep : (r.keep t).scale = r.scale := rfl

@[simp] lemma word_keep : (r.keep t).word = r.word := rfl

@[simp] lemma width_keep : (r.keep t).width = r.width := rfl

@[simp] lemma leaf_keep : (r.keep t).star.Leaf i ↔ r.star.Leaf i ∧ i ∈ t := by
  simp only [Aster.Leaf, mem_face_keep, root_keep]; tauto

lemma keep_star_mono {t t' : Set ℝ} (h : t ⊆ t') :
    (r.keep t).star ≤ (r.keep t').star := by
  refine Aster.le_root ?_ rfl (fun _ _ => le_refl _)
  simp only [Finset.subset_iff, mem_face_keep]
  exact fun i h' => ⟨h'.1, h'.2.imp_right (fun hi => h hi)⟩

lemma keep_le : (r.keep t).star ≤ r.star :=
  Aster.le_root (fun _ h => ((r.mem_face_keep _).mp h).1) rfl (fun _ _ => le_refl _)

lemma leaves_keep : (r.keep t).leaves ⊆ r.leaves := by
  simp [Finset.subset_iff]
  exact fun _ h _ => h


lemma live_keep (d) : (r.keep t).live d ⊆ r.live d :=
  fun _ h => Or.imp_left (fun hi => (r.keep_le t).1 hi) h

lemma keep_keep (t' : Set ℝ) : (r.keep t).keep t' = r.keep (t ∩ t') := by
  refine Ribbon.ext (Aster.ext ?_ rfl rfl) rfl rfl rfl
  ext; simp; tauto

@[simp] lemma keep_univ : r.keep Set.univ = r := by
  refine Ribbon.ext (Aster.ext ?_ rfl rfl) rfl rfl rfl
  ext; simp

lemma face_rectangle : r.rectangle.star.face = {r.star.root} := by
  ext; simp [rectangle]; rintro rfl; exact r.star.root_mem

variable {r}

lemma Good.keep_of (h : r.Good d s)
    (hp : ∀ i ∈ r.leaves, i ∉ t → 0 ≤ r.width i) :
    (r.keep t).Good d s := by
  refine h.of (r.live_keep t d) ?_ ?_ h.pos
  · intro i hi; exact h.arithmetic i (((r.leaf_keep _).mp hi).1)
  intro i hi
  by_cases e : i ∈ r.star.face
  · simp [e] at hi
    exact hp i (r.mem_leaves.mpr ⟨e, hi.1⟩) hi.2
  · exact h.spectator i e

lemma Good.keep (h : r.Good d s) (hp : r.Passive) : (r.keep t).Good d s :=
  h.keep_of t fun i hi _ => hp i ((r.mem_leaves).mp hi).2

lemma Critical.keep (h : r.Critical) : (r.keep t).Critical :=
  fun i hi => h i (r.leaves_keep t hi)
end

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
