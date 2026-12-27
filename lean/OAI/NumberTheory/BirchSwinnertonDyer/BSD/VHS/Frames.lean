module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs

/-!
Adapted frames: spans, coordinates, triangular changes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {g h : Matrix ι ι ℂ}

/-! ### Abbreviations for matrix manipulation -/

lemma mat_det_unit (hg : IsUnit g) : IsUnit g.det :=
  g.isUnit_iff_isUnit_det.mp hg

lemma mat_inv_mul (hg : IsUnit g) : g⁻¹ * g = 1 :=
  g.nonsing_inv_mul (mat_det_unit hg)

lemma mat_mul_inv (hg : IsUnit g) : g * g⁻¹ = 1 :=
  g.mul_nonsing_inv (mat_det_unit hg)

lemma mat_inv_unit (hg : IsUnit g) : IsUnit g⁻¹ :=
  IsUnit.of_mul_eq_one _ (mat_inv_mul hg)

lemma mat_inv_mulVec (hg : IsUnit g) (v : ι → ℂ) : g⁻¹ *ᵥ g *ᵥ v = v := by
  rw [mulVec_mulVec, mat_inv_mul hg, one_mulVec]

lemma mat_mulVec_inv (hg : IsUnit g) (v : ι → ℂ) : g *ᵥ g⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mat_mul_inv hg, one_mulVec]

lemma coords_col (hg : IsUnit g) (j : ι) : g⁻¹ *ᵥ g.col j = Pi.single j 1 := by
  rw [← mulVec_single_one, mat_inv_mulVec hg]

omit [DecidableEq ι] in
lemma mulVec_sum_col {κ : Type*} (A : Matrix κ ι ℂ) (x : ι → ℂ) :
    A *ᵥ x = ∑ i, x i • A.col i := by
  ext j
  simp [mulVec, dotProduct, mul_comm]

lemma sum_coords_col (hg : IsUnit g) (x : ι → ℂ) :
    ∑ i, (g⁻¹ *ᵥ x) i • g.col i = x := by
  rw [← mulVec_sum_col, mat_mulVec_inv hg]

lemma mem_span_col (hg : IsUnit g) (s : Set ι) (v : ι → ℂ) :
    v ∈ Submodule.span ℂ (g.col '' s) ↔ ∀ i ∉ s, (g⁻¹ *ᵥ v) i = 0 := by
  constructor
  · intro hv i hi
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨j,hj,rfl⟩
      simp [coords_col hg, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm]
    | zero => simp
    | add x y hx hy ex ey => simp [mulVec_add, ex, ey]
    | smul c x hx ex => simp [mulVec_smul, ex]
  · intro hv
    rw [← sum_coords_col hg v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hi,rfl⟩)
    · simp [hv i hi]

lemma finrank_span_col (hg : IsUnit g) (s : Set ι) :
    Module.finrank ℂ (Submodule.span ℂ (g.col '' s)) = s.ncard := by
  classical
  rw [← _root_.Set.range_domRestrict, finrank_span_eq_card]
  · simp [Set.ncard_eq_toFinset_card']
  exact (linearIndependent_cols_of_isUnit hg).comp _ Subtype.val_injective

variable {w : ι → ℤ} {F : Fil ι}

lemma mem_colPure (hg : IsUnit g) (p : ℤ) (x : ι → ℂ) :
    x ∈ colPure w g p ↔ ∀ i, w i ≠ p → (g⁻¹ *ᵥ x) i = 0 :=
  mem_span_col hg _ _

omit [Fintype ι] [DecidableEq ι] in
lemma col_mem_colPure (w : ι → ℤ) (g : Matrix ι ι ℂ) (i : ι) :
    g.col i ∈ colPure w g (w i) :=
  Submodule.subset_span ⟨_,rfl,rfl⟩

lemma frames_colFil (w : ι → ℤ) (hg : IsUnit g) :
    Frames w (colFil w g) g := ⟨hg,rfl⟩

namespace Frames
variable (hg : Frames w F g)
include hg

lemma pure_le (p : ℤ) : colPure w g p ≤ F p := by
  rw [hg.flag]
  exact Submodule.span_mono (image_mono fun _ h => (show _ = p from h).ge)

lemma col_mem (i : ι) : g.col i ∈ F (w i) :=
  hg.pure_le _ (col_mem_colPure w g i)

lemma antitone : Antitone F := by
  rw [hg.flag]
  exact fun _ _ h => Submodule.span_mono (image_mono fun _ hi => h.trans hi)

lemma mem_iff {x : ι → ℂ} {p : ℤ} :
    x ∈ F p ↔ ∀ i, w i < p → (g⁻¹ *ᵥ x) i = 0 := by
  simp [hg.flag, colFil, mem_span_col hg.isUnit]

lemma mulVec_mem_iff {x : ι → ℂ} {p : ℤ} :
    g *ᵥ x ∈ F p ↔ ∀ i, w i < p → x i = 0 := by
  rw [hg.mem_iff, mat_inv_mulVec hg.isUnit]

lemma finrank (p : ℤ) :
    Module.finrank ℂ (F p) = {i | p ≤ w i}.ncard := by
  rw [hg.flag, colFil, finrank_span_col hg.isUnit]

lemma eq_top {p : ℤ} (hp : ∀ i, p ≤ w i) : F p = ⊤ :=
  top_unique fun _ _ => hg.mem_iff.mpr fun i hi => (not_lt_of_ge (hp i) hi).elim

lemma eq_bot {p : ℤ} (hp : ∀ i, w i < p) : F p = ⊥ := by
  rw [hg.flag, colFil]
  have : {i | p ≤ w i} = ∅ := eq_empty_iff_forall_notMem.mpr fun i => not_le.mpr (hp i)
  rw [this, image_empty, Submodule.span_empty]

lemma change (hh : IsUnit h) (hcol : ∀ j, h.col j ∈ F (w j)) :
    Frames w F h := by
  refine ⟨hh, funext fun p => Eq.symm ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hg.antitone hi (hcol i)
  · rw [(frames_colFil w hh).finrank, hg.finrank]

lemma transition (hh : Frames w F h) (i j : ι) (hij : w i < w j) :
    (g⁻¹ * h) i j = 0 :=
  hg.mem_iff.mp (hh.col_mem j) i hij

lemma mul_right (hh : IsUnit h) (hz : ∀ i j, w i < w j → h i j = 0) :
    Frames w F (g * h) :=
  hg.change (hg.isUnit.mul hh) fun j =>
    show g *ᵥ h.col j ∈ F (w j) from hg.mulVec_mem_iff.mpr fun i => hz i j

end Frames

section
variable {κ ν : Type*}
omit [DecidableEq ι]

lemma mem_pushFil (A : Matrix κ ι ℂ) (F : Fil ι) {p : ℤ} {y : κ → ℂ} :
    y ∈ pushFil A F p ↔ ∃ x ∈ F p, A *ᵥ x = y := Iff.rfl

lemma mulVec_mem_pushFil (A : Matrix κ ι ℂ) {x : ι → ℂ} {p : ℤ} (hx : x ∈ F p) :
    A *ᵥ x ∈ pushFil A F p :=
  ⟨x,hx,rfl⟩

lemma pushFil_mul [Fintype κ] (B : Matrix ν κ ℂ) (A : Matrix κ ι ℂ) (F : Fil ι) :
    pushFil (B * A) F = pushFil B (pushFil A F) := by
  ext p x
  simp [mem_pushFil, mulVec_mulVec]

end

lemma pushFil_one (F : Fil ι) : pushFil 1 F = F := by
  ext p x
  simp [mem_pushFil]

omit [DecidableEq ι] in
lemma pushFil_colFil (A g : Matrix ι ι ℂ) (w : ι → ℤ) :
    pushFil A (colFil w g) = colFil w (A * g) := by
  funext p
  rw [pushFil, colFil, Submodule.map_span, image_image]
  rfl

omit [DecidableEq ι] in
lemma pushFil_colPure (A g : Matrix ι ι ℂ) (w : ι → ℤ) :
    pushFil A (colPure w g) = colPure w (A * g) := by
  funext p
  rw [pushFil, colPure, Submodule.map_span, image_image]
  rfl

lemma mem_pushFil_iff {A : Matrix ι ι ℂ} (hA : IsUnit A) {p : ℤ} {x : ι → ℂ} :
    x ∈ pushFil A F p ↔ A⁻¹ *ᵥ x ∈ F p := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [mulVecLin_apply, mat_inv_mulVec hA]
  · exact fun hx => ⟨_,hx,mat_mulVec_inv hA _⟩

lemma Frames.push (hg : Frames w F g) {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    Frames w (pushFil A F) (A * g) := by
  refine ⟨hA.mul hg.isUnit, ?_⟩
  rw [hg.flag, pushFil_colFil]

section limit
variable {X : Type*} {l : Filter X} {f : X → Matrix ι ι ℂ}

lemma contAt_mat_inv (hg : IsUnit g) : ContinuousAt Inv.inv g := by
  apply continuousAt_matrix_inv g
  rw [funext (fun x : ℂ => Ring.inverse_eq_inv x)]
  exact continuousAt_inv₀ (mat_det_unit hg).ne_zero

lemma tendsto_mat_inv (hf : Tendsto f l (𝓝 g)) (hg : IsUnit g) :
    Tendsto (fun t => (f t)⁻¹) l (𝓝 (g⁻¹)) :=
  (contAt_mat_inv hg).tendsto.comp hf

omit [DecidableEq ι] in
lemma tendsto_mulVec (hf : Tendsto f l (𝓝 g)) {v : X → ι → ℂ} {x : ι → ℂ}
    (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun t => f t *ᵥ v t) l (𝓝 (g *ᵥ x)) := by
  have hc : Continuous (fun p : Matrix ι ι ℂ × (ι → ℂ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have ht := (hc.tendsto (g, x)).comp (hf.prodMk_nhds hv)
  exact ht

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_col (hf : Tendsto f l (𝓝 g)) (i : ι) :
    Tendsto (fun t => (f t).col i) l (𝓝 (g.col i)) := by
  have hc : Continuous (fun A : Matrix ι ι ℂ => A.col i) :=
    continuous_pi fun j => continuous_id.matrix_elem j i
  exact (hc.tendsto g).comp hf

variable [l.NeBot] {G : X → Fil ι}

/-- Limit membership through converging frames. -/
lemma Frames.mem_of_tendsto (hg : Frames w F g)
    (hf : Tendsto f l (𝓝 g)) (hF : ∀ᶠ t in l, Frames w (G t) (f t))
    {v : X → ι → ℂ} {x : ι → ℂ} (hv : Tendsto v l (𝓝 x))
    {p : ℤ} (hmem : ∀ᶠ t in l, v t ∈ G t p) : x ∈ F p := by
  rw [hg.mem_iff]
  intro i hi
  have h := tendsto_mulVec (tendsto_mat_inv hf hg.isUnit) hv
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp h i) tendsto_const_nhds
  filter_upwards [hF,hmem] with t ht hm
  exact ht.mem_iff.mp hm i hi

/-- A converging family of frames for the same flag has the same limit flag
if the limiting matrix is invertible. -/
lemma Frames.change_of_tendsto (hg : Frames w F g)
    (hf : Tendsto f l (𝓝 g)) (hF : ∀ᶠ t in l, Frames w (G t) (f t))
    {f' : X → Matrix ι ι ℂ} (hf' : Tendsto f' l (𝓝 h)) (hh : IsUnit h)
    (hF' : ∀ᶠ t in l, Frames w (G t) (f' t)) :
    Frames w F h := by
  apply hg.change hh
  intro i
  exact hg.mem_of_tendsto hf hF (tendsto_col hf' i)
    (hF'.mono fun t ht => ht.col_mem i)

end limit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
