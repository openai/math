module

public import OAI.NumberTheory.Langlands.AG.EulerCut
public import OAI.NumberTheory.Langlands.AG.ZerosTensor
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Euler cut for a line bundle
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI

variable {k : Type} [Field k] {X : Space k}
variable {E F : QC X} {z : Cy X} {i : ℤ}

/-- Section nonzero on each point in support of z. -/
def Cy.Regular (s : E.Sec) (z : Cy X) : Prop :=
  z ∈ Cy.supported (s.zeroSet)ᶜ

lemma Cy.regular_gen {s : E.Sec} {x : X.Pt} :
    Regular s (gen x) ↔ x ∉ s.zeroSet := gen_supported

variable [ChowBM k] [Biv (Space k)] [Orientation k]

variable (k) in
/-- For a line section meeting a point cycle properly, the Euler cut
is effective with the expected support. -/
class LineCutAPI : Prop where
  positive {X : Space k} [Good X] {E : QC X} (he : E.HasRank 1)
      {s : E.Sec} {x : X.Pt} (h : x ∉ s.zeroSet) :
    0 ≤ Cy.eCut s (Cy.gen x) ∧
      Cy.carrier (Cy.eCut s (Cy.gen x)) = closure {x} ∩ s.zeroSet

namespace Cy
variable [Good X]

section
variable [LineCutAPI k]

lemma eCut_nonneg (he : E.HasRank 1) {s : E.Sec} (hs : Regular s z) (hz : 0 ≤ z) :
    0 ≤ eCut s z := by
  refine nonneg_induction hs hz (by simp) ?_ ?_ (fun x hx => (LineCutAPI.positive he hx).1)
  · intro a b ha hb
    rw [map_add]
    exact add_nonneg ha hb
  · intro r hr a ha
    rw [map_smul]
    exact smul_nonneg hr ha

lemma eCut_mono (he : E.HasRank 1) {s : E.Sec} {w : Cy X}
    (hz : Regular s z) (hw : Regular s w) (h : z ≤ w) :
    eCut s z ≤ eCut s w := by
  have := eCut_nonneg he (s := s) (Submodule.sub_mem _ hw hz) (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this

lemma carrier_eCut_eq [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
    (he : E.HasRank 1) {s : E.Sec} (hs : Regular s z) (hz : 0 ≤ z) :
    carrier (eCut s z) = carrier z ∩ s.zeroSet := by
  refine (carrier_eCut he s z).antisymm ?_
  rintro y ⟨hy,hys⟩
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨r,hr,h⟩ := smul_mem hz hx
  have l := eCut_mono he (Submodule.smul_mem _ r (regular_gen.mpr (hs hx))) hs h
  rw [map_smul] at l
  obtain ⟨hn,e⟩ := LineCutAPI.positive he (s := s) (hs hx)
  apply carrier_mono (smul_nonneg hr.le hn) l
  have : y ∈ carrier (eCut s (gen x)) := e.symm ▸ And.intro hxy hys
  simpa only [carrier, Finsupp.support_smul_eq hr.ne'] using this

end

variable [CycleAPI k]

omit [Orientation k] in
lemma regular_iff {s : E.Sec} (hi : z ∈ graded X i) :
    Regular s z ↔ carrier z ∩ s.zeroSet ⊆ dimLE X (i-1) := by
  constructor
  · rintro h y ⟨hy,hys⟩
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
    have := t0 X
    have hne : x ≠ y := fun e => h hx (e ▸ hys)
    have := iDim_lt (dim_finite X) ((pt_le_iff.mpr hxy).lt_of_ne hne)
    have := mem_graded.mp hi x hx
    rw [mem_dimLE]
    omega
  · intro h x hx hs
    have := mem_dimLE.mp (h ⟨supported_carrier z hx,hs⟩)
    have := mem_graded.mp hi x hx
    omega

omit [Orientation k] in
lemma Regular.dimLE {s : E.Sec} (hs : Regular s z) (hi : z ∈ graded X i) :
    carrier z ∩ s.zeroSet ⊆ dimLE X (i-1) := (regular_iff hi).mp hs

variable [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]

lemma eCut_iso {r : ℕ} (e : E ≅ F) (he : E.HasRank r) (hf : F.HasRank r)
    (s : E.Sec) (hi : z ∈ graded X i)
    (l : carrier z ∩ s.zeroSet ⊆ dimLE X (i-r)) :
    eCut (s.map e.hom) z = eCut s z := by
  have hc := closed_carrier z
  have := locus.good hc
  have hs := s.isClosed_zeroSet he.isBundle
  have hz := supported_carrier z
  refine rep_inj (hc.inter hs) l ?_ (eCut_graded hf _ hi)
    (eCut_supported he s hc hz) (eCut_graded he _ hi) ?_
  · rw [← s.zeroSet_iso e]
    exact eCut_supported hf _ hc hz
  · rw [rep_eCut hf _ hc hs (s.zeroSet_iso e).le hz,
      rep_eCut he s hc hs le_rfl hz, eulerOn_iso e he s hs]

lemma eCut_tensor (he : E.HasRank 1) (hf : F.HasRank 1) {s : E.Sec} {t : F.Sec}
    (hi : z ∈ graded X i) (hs : Regular s z) (ht : Regular t z) :
    eCut (s.tensor t) z = eCut s z + eCut t z := by
  have hc := closed_carrier z
  have := locus.good hc
  have hu : (E.tensor F).HasRank 1 := he.tensor hf
  have h := (s.tensor t).isClosed_zeroSet hu.isBundle
  have hz := supported_carrier z
  have ls : s.zeroSet ⊆ _ := Set.subset_union_left.trans (s.zeroSet_tensor t).ge
  have lt : t.zeroSet ⊆ _ := Set.subset_union_right.trans (s.zeroSet_tensor t).ge
  refine rep_inj (hc.inter h) ?_ (eCut_supported hu _ hc hz) (eCut_graded hu _ hi) ?_
    (Submodule.add_mem _ (eCut_graded he s hi) (eCut_graded hf t hi)) ?_
  · rw [s.zeroSet_tensor, Set.inter_union_distrib_left]
    exact Set.union_subset (hs.dimLE hi) (ht.dimLE hi)
  · exact Submodule.add_mem _
      (supported_mono (Set.inter_subset_inter_right _ ls) (eCut_supported he s hc hz))
      (supported_mono (Set.inter_subset_inter_right _ lt) (eCut_supported hf t hc hz))
  · rw [rep_eCut hu _ hc h le_rfl hz, map_add, rep_eCut he s hc h ls hz,
      rep_eCut hf t hc h lt hz, eulerOn_tensor he hf s t h ls lt, Op.add_act]
    rfl

end Cy
end OAI.NumberTheory.Langlands.AG
