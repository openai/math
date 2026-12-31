module

public import OAI.NumberTheory.Langlands.AG.Wing.Lit
public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-! # Cycles of a single grade filling their carrier -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {z : Cy X} {d : ℕ}

namespace Full

lemma dense (h : Full z d) {s : Set X.Pt} (hs : ∀ x, iDim x = d → x ∈ s) : Dense s := by
  suffices Cy.carrier z ⊆ closure s from fun x => this (h.carrier.symm ▸ Set.mem_univ x)
  exact (Cy.carrier_subset isClosed_closure).mpr fun x hx => subset_closure (hs x (h.graded hx))

lemma crowd (h : Full z d) {s : Set X.Pt} {i : ℤ} (hs : s ⊆ dimLE X i) (hi : i < d) :
    Dense sᶜ :=
  h.dense fun _ hx h' => not_le.mpr hi (hx ▸ hs h' : (d : ℤ) ≤ i)

lemma ne [Nonempty X.Pt] (h : Full z d) : z ≠ 0 := by
  rintro rfl
  have := h.carrier
  simp [Cy.carrier] at this
  exact Set.univ_nonempty.ne_empty this.symm

lemma smul {r : ℚ} (h : Full z d) (hr : 0 < r) : Full (r • z) d := by
  refine ⟨Submodule.smul_mem _ _ h.graded, ?_, Cy.smul_nonneg hr.le h.nonneg⟩
  have eq : (r • z).support = z.support := by ext; simp [hr.ne']
  rw [Cy.carrier, eq]
  exact h.carrier

lemma generic [PreirreducibleSpace X.Pt] [Nonempty X.Pt] (h : Full z d) :
    ∃ x, x ∈ z.support ∧ Set.univ ⊆ closure {x} := by
  classical
  let t := z.support.image fun x => closure {x}
  have hi : IsIrreducible (Set.univ : Set X.Pt) :=
    ⟨Set.univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
  have hc : ∀ s ∈ t, IsClosed s := by
    intro s hs
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
    exact isClosed_closure
  have he : Set.univ ⊆ ⋃₀ (t : Set (Set X.Pt)) := by
    rw [← h.carrier]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨_, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hxy⟩
  obtain ⟨s, hs, hst⟩ := isIrreducible_iff_sUnion_isClosed.mp hi t hc he
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨y, hy, hst⟩

variable [ChowBM k] [Biv (Space k)] [CycleAPI k] [Good X] [Good Y]

lemma bound (h : Full z d) (x : X.Pt) : iDim x ≤ d :=
  Cy.carrier_dimLE (CycleAPI.dim_finite X) h.graded
    (show x ∈ Cy.carrier z from h.carrier.symm ▸ Set.mem_univ _)

lemma bound_range (h : Full z d) (f : X ⟶ Y) :
    Set.range (ptMap f) ⊆ dimLE Y d := by
  rintro _ ⟨x, rfl⟩
  exact le_trans (CycleAPI.ptMap_le f x) (h.bound x)

lemma scalar [PreirreducibleSpace X.Pt] (h : Full z d)
    {w : Cy X} (hw : w ∈ Cy.graded X d) : ∃ r : ℚ, w = r • z := by
  rcases isEmpty_or_nonempty X.Pt with a | a
  · exact ⟨0, Finsupp.ext fun x => isEmptyElim x⟩
  obtain ⟨x, hx, e⟩ := h.generic
  refine ⟨w x / z x, Finsupp.ext fun y => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst y
    exact (div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hx)).symm
  have := CycleAPI.t0 X
  have xy : x < y :=
    lt_of_le_of_ne (show x ≤ y from specializes_iff_mem_closure.mpr (e (Set.mem_univ y))) hxy
  have hd : iDim y ≠ d := (lt_of_lt_of_eq (iDim_lt (CycleAPI.dim_finite X) xy) (h.graded hx)).ne
  have ey {b : Cy X} (hb : b ∈ Cy.graded X d) : b y = 0 :=
    not_ne_iff.mp fun ne => hd (hb (Finsupp.mem_support_iff.mpr ne))
  rw [ey hw, ey h.graded, mul_zero]

variable {f : X ⟶ Y}

lemma cover (h : Full z d) (hf : BProper f) (hi : Function.Injective (ptMap f)) :
    Set.range (ptMap f) ⊆ Cy.carrier (Cy.push f z) := by
  rintro _ ⟨x, rfl⟩
  change x ∈ ptMap f ⁻¹' Cy.carrier (Cy.push f z)
  rw [← Cy.carrier_eq_push hf hi, h.carrier]
  trivial

lemma scalar_push [PreirreducibleSpace X.Pt] (h : Full z d) (hf : BProper f)
    (hi : Function.Injective (ptMap f)) {w : Cy Y}
    (hw : w ∈ Cy.graded Y d) (hs : Cy.carrier w ⊆ Set.range (ptMap f)) :
    ∃ r : ℚ, w = r • Cy.push f z := by
  obtain ⟨w, _, hw', rfl⟩ := Cy.exists_push hf hi hs (Cy.supported_carrier w) hw
  obtain ⟨r, rfl⟩ := h.scalar hw'
  exact ⟨r, map_smul _ _ _⟩

lemma image (h : Full z d) (hf : BProper f) (hi : Function.Bijective (ptMap f)) :
    Full (Cy.push f z) d :=
  ⟨Cy.push_graded hf h.graded, Set.eq_univ_of_forall fun x => h.cover hf hi.1 (hi.2 x),
    Cy.push_nonneg hf h.nonneg⟩

end Full

lemma preirr_dense [PreirreducibleSpace X.Pt] {f : X ⟶ Y} (h : Dense (Set.range (ptMap f))) :
    PreirreducibleSpace Y.Pt := by
  constructor
  rw [← h.closure_eq, ← Set.image_univ]
  exact (PreirreducibleSpace.isPreirreducible_univ.image _ (continuous_ptMap f).continuousOn).closure

end OAI.NumberTheory.Langlands.AG.Wing
