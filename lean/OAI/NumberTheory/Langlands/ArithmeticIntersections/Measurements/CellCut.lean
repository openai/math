module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.Subdivisions

/-! Binary subdivisions by an affine half-space. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c d : Cell E} {v z : E} {b : ℝ}

namespace Cell

/-- A legitimate binary cut. Excludes a through-origin cut on a central cell
and excludes the zero threshold for the zero functional. -/
def CanCut (c : Cell E) (v : E) (b : ℝ) : Prop :=
  b ≠ 0 ∨ (v ≠ 0 ∧ ¬c.IsCentral)

theorem CanCut.neg (h : c.CanCut v b) : c.CanCut (-v) (-b) := by
  simpa only [CanCut, ne_eq, neg_eq_zero] using h

theorem CanCut.mono (h : c.CanCut v b) (hd : d ≤ c) : d.CanCut v b :=
  h.imp_right (And.imp_right (fun hn h' => hn (h'.mono hd)))

/-- Cutting by an open half-space. -/
def cut (c : Cell E) (v : E) (b : ℝ) (h : c.CanCut v b) : Cell E where
  carrier := (c : Set E) ∩ half v b
  finite_half := by
    classical
    obtain ⟨s, hs⟩ := c.finite_half
    rw [carrier_eq_coe] at hs
    refine ⟨insert (v, b) s, ?_⟩
    rw [Finset.set_biInter_insert, hs, inter_comm]
  decision := by
    rcases h with hb | ⟨-, hc⟩
    · exact (c ⊓ halfCell v b hb).decision
    · exact Or.inr (fun hz => not_mem_closure hc (closure_mono inter_subset_left hz))

@[simp] theorem mem_cut {h} :
    z ∈ c.cut v b h ↔ z ∈ c ∧ ⟪v, z⟫ < b := Iff.rfl

theorem cut_le (h : c.CanCut v b) : c.cut v b h ≤ c := inter_subset_left

theorem cut_eq_inf_halfCell (h : c.CanCut v b) (hb : b ≠ 0) :
    c.cut v b h = c ⊓ halfCell v b hb := rfl

theorem inf_cut (d : Cell E) (h : c.CanCut v b) :
    d ⊓ c.cut v b h = (d ⊓ c).cut v b (h.mono inf_le_right) := by
  ext; simp only [mem_inf, mem_cut, and_assoc]

theorem disjoint_cut (h : c.CanCut v b) :
    Disjoint (c.cut v b h) (c.cut (-v) (-b) h.neg) := by
  refine disjoint_iff_notMem.mpr (fun z hz hz' => ?_)
  have hlt := (mem_cut.mp hz').2
  rw [inner_neg_left, neg_lt_neg_iff] at hlt
  exact hlt.not_gt (mem_cut.mp hz).2

end Cell

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Nondegenerate affine threshold surfaces are null. -/
theorem volume_inner_eq (h : v ≠ 0 ∨ b ≠ 0) :
    volume {z | ⟪v, z⟫ = b} = 0 := by
  let H : AffineSubspace ℝ E := ⟨{z | ⟪v, z⟫ = b}, by
    intro t x y z hx hy hz
    simp only [mem_ofPred_eq] at hx hy hz
    change ⟪v, t • (x - y) + z⟫ = b
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, hx, hy, hz,
        sub_self, mul_zero, zero_add]⟩
  refine volume.addHaar_affineSubspace H ?_
  intro he
  have hf (x : E) : ⟪v, x⟫ = b := show x ∈ H from by simp [he]
  have hb : b = 0 := by simpa using (hf 0).symm
  subst b
  exact (h.resolve_right (not_not_intro rfl)) (inner_self_eq_zero.mp (hf v))

namespace Cell

/-- Binary subdivision by the two opposite cuts. -/
theorem subdivision_cut (h : c.CanCut v b) :
    Subdivision Finset.univ (fun i => cond i (c.cut v b h) (c.cut (-v) (-b) h.neg)) c where
  le i _ := by
    cases i
    · exact cut_le h.neg
    · exact cut_le h
  disjoint := by
    rintro (_|_) _ (_|_) _ hn
    · exact (hn rfl).elim
    · exact (disjoint_cut h).symm
    · exact disjoint_cut h
    · exact (hn rfl).elim
  cover := by
    have hne : ∀ᵐ z ∂volume, ⟪v, z⟫ ≠ b := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact volume_inner_eq (h.elim Or.inr (fun hv => Or.inl hv.1))
    filter_upwards [hne] with z hn hz
    rcases hn.lt_or_gt with hlt | hgt
    · exact ⟨true, Finset.mem_univ _, hz, hlt⟩
    · refine ⟨false, Finset.mem_univ _, (mem_cut (h := h.neg)).mpr ⟨hz, ?_⟩⟩
      simpa only [inner_neg_left, neg_lt_neg_iff]

theorem subdivision_inf_halfCell (hb : b ≠ 0) :
    Subdivision Finset.univ (fun i => cond i
      (c ⊓ halfCell v b hb) (c ⊓ halfCell (-v) (-b) (neg_ne_zero.mpr hb))) c :=
  subdivision_cut (Or.inl hb)

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
