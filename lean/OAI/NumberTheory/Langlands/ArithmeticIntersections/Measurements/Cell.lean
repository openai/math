module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane

/-!
Frequency cells in an apartment, as in Paper 1, measurements:X.

Top and bottom cells are the space and the empty set. Infimum is intersection.
Cells are also acted on by positive dilations. Subdivision is defined for a finite family
(possibly empty). Coverage is required only almost everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A cell given by finitely many strict affine inequalities, with all
or none of a neighborhood of 0. -/
structure Cell where
  carrier : Set E
  finite_half : ∃ s : Finset (E × ℝ), carrier = ⋂ i ∈ s, half i.1 i.2
  decision : 0 ∈ carrier ∨ 0 ∉ closure carrier

namespace Cell

variable {E}

instance : SetLike (Cell E) E where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[simp] lemma carrier_eq_coe (c : Cell E) : c.carrier = c := rfl

@[ext] theorem ext {c d : Cell E} (h : ∀ z, z ∈ c ↔ z ∈ d) : c = d := SetLike.ext h

instance : PartialOrder (Cell E) := .ofSetLike (Cell E) E

/-- Central cells are exactly those that contain the origin. -/
def IsCentral (c : Cell E) := (0 : E) ∈ c

/-- Noncentral cells are bounded away from zero. -/
theorem not_mem_closure {c : Cell E} (hc : ¬ c.IsCentral) : (0 : E) ∉ closure (c : Set E) :=
  c.decision.resolve_left hc

instance : SemilatticeInf (Cell E) where
  inf c d := {
    carrier := (c : Set E) ∩ d
    finite_half := by
      classical
      obtain ⟨s, hs⟩ := c.finite_half
      obtain ⟨t, ht⟩ := d.finite_half
      refine ⟨s ∪ t, ?_⟩
      simp only [carrier_eq_coe] at hs ht
      rw [hs, ht]
      ext
      simp only [mem_inter_iff, mem_iInter, Finset.mem_union, or_imp, forall_and]
    decision := by
      rcases c.decision with hc|hc
      · rcases d.decision with hd|hd
        · exact Or.inl ⟨hc, hd⟩
        · exact Or.inr (fun h => hd (closure_mono inter_subset_right h))
      · exact Or.inr (fun h => hc (closure_mono inter_subset_left h))
  }
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter

instance : BoundedOrder (Cell E) where
  top := ⟨univ, ⟨∅, by simp⟩, Or.inl (mem_univ _)⟩
  le_top _ := subset_univ _
  bot := ⟨∅, ⟨{(0,0)}, by ext; simp⟩, Or.inr (by simp)⟩
  bot_le _ := empty_subset _

@[simp] lemma coe_inf (c d : Cell E) : ((c ⊓ d : Cell E) : Set E) = (c : Set E) ∩ d := rfl
@[simp] lemma coe_top : ((⊤ : Cell E) : Set E) = univ := rfl
@[simp] lemma coe_bot : ((⊥ : Cell E) : Set E) = ∅ := rfl

@[simp] lemma mem_inf {z : E} {c d : Cell E} : z ∈ c ⊓ d ↔ z ∈ c ∧ z ∈ d := Iff.rfl
@[simp] lemma mem_top (z : E) : z ∈ (⊤ : Cell E) := mem_univ z
@[simp] lemma not_mem_bot (z : E) : z ∉ (⊥ : Cell E) := id

lemma isOpen (c : Cell E) : IsOpen (c : Set E) := by
  obtain ⟨s, hs⟩ := c.finite_half
  simp only [carrier_eq_coe] at hs
  rw [hs]
  exact isOpen_biInter_finset fun _ _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const

lemma measurableSet [MeasurableSpace E] [BorelSpace E] (c : Cell E) : MeasurableSet (c : Set E) := c.isOpen.measurableSet

/-- Dilation by a **nonzero** real, defined as inverse image by inverse multiplication
(returns top or bottom according as 0 belongs at scalar zero). -/
def dilate (x : ℝ) (c : Cell E) : Cell E where
  carrier := (fun z => x⁻¹ • z) ⁻¹' c
  finite_half := by
    obtain ⟨s, hs⟩ := c.finite_half
    classical
    refine ⟨s.image (fun i => (x⁻¹ • i.1,i.2)), ?_⟩
    simp only [carrier_eq_coe] at hs
    ext
    simp only [hs, mem_preimage, mem_iInter, mem_half, Finset.forall_mem_image,
      real_inner_smul_left, real_inner_smul_right]
  decision := by
    rcases c.decision with h|h
    · left
      simpa using h
    · right
      intro hz
      apply h
      have hc : Continuous (fun z : E => x⁻¹ • z) := continuous_id.const_smul x⁻¹
      simpa using hc.closure_preimage_subset (c : Set E) hz

@[simp] lemma mem_dilate {x : ℝ} {c : Cell E} {z : E} :
    z ∈ dilate x c ↔ x⁻¹ • z ∈ c := Iff.rfl

/-- Half cell with threshold not through zero. -/
def halfCell (v : E) (b : ℝ) (hb : b ≠ 0) : Cell E where
  carrier := half v b
  finite_half := ⟨{(v,b)}, by simp⟩
  decision := by
    rcases hb.lt_or_gt with hb|hb
    · right
      have sub : closure (half v b) ⊆ {z | ⟪v, z⟫ ≤ b} := closure_minimal
        (fun _ h => le_of_lt ((mem_half _).mp h)) (isClosed_le (continuous_const.inner continuous_id) continuous_const)
      intro h
      apply hb.not_ge
      simpa using sub h
    · left
      simpa

@[simp] lemma mem_halfCell {v : E} {b : ℝ} {hb} {z : E} :
    z ∈ halfCell v b hb ↔ ⟪v, z⟫ < b := Iff.rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The finite family of cells indexed by `s` subdivides `c`.
This does not prohibit repeated bottom cells. -/
structure Subdivision {ι : Type*} (s : Finset ι) (f : ι → Cell E) (c : Cell E) : Prop where
  le : ∀ i ∈ s, f i ≤ c
  disjoint : (s : Set ι).PairwiseDisjoint f
  cover : ∀ᵐ z : E ∂volume, z ∈ c → ∃ i ∈ s, z ∈ f i

abbrev IsSubdivision (s : Finset (Cell E)) (c : Cell E) := Subdivision s id c

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
