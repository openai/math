module

public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! The ambient spans of frames. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p


variable {d e : ℝ} {z : ι → FrameC p}

lemma cols_apply [Fintype κ] (m : Matrix ι κ R) (a : κ → A) :
    cols m a = m *ᵥ (algebraMap A R ∘ a) := rfl

lemma mem_deep : z ∈ deep p ι d ↔ ∀ i, z i ∈ ideal p d :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

lemma deep_anti (h : d ≤ e) : deep p ι e ≤ deep p ι d :=
  fun _ hz => mem_deep.mpr fun i => ideal_anti h (mem_deep.mp hz i)

variable [Fintype ι]

lemma deep_mulVec (m : Matrix κ ι R) (hz : z ∈ deep p ι d) : m *ᵥ z ∈ deep p κ d :=
  mem_deep.mpr fun _ => sum_mem fun i _ => Ideal.mul_mem_left _ _ (mem_deep.mp hz i)

variable [DecidableEq ι] {x y : Fr p ι}

lemma span_anti (h : d ≤ e) : span e x ≤ span d x :=
  sup_le_sup le_rfl (deep_anti h)

lemma deep_le_span : deep p ι d ≤ span d x := le_sup_right

lemma mem_span : z ∈ span d x ↔ ∀ i, IsInt d (((x⁻¹).val *ᵥ z) i) := by
  constructor
  · rintro hz i
    rcases Submodule.mem_sup.mp hz with ⟨_,⟨a,rfl⟩,v,hv,rfl⟩

    rw [cols_apply, mulVec_add, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mulVec, Pi.add_apply]
    exact (isInt_algebraMap _).add (isInt_of_mem (mem_deep.mp (deep_mulVec _ hv) i))
  · intro hz
    choose a ha using hz
    have hv : (x⁻¹).val *ᵥ z - (algebraMap A R ∘ a) ∈ deep p ι d := mem_deep.mpr ha
    refine Submodule.mem_sup.mpr ⟨_, ⟨a,rfl⟩, _, deep_mulVec x.val hv, ?_⟩
    rw [cols_apply, mulVec_sub, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mulVec, add_sub_cancel]

omit [Fintype ι] [DecidableEq ι] in
lemma cols_single [Fintype κ] [DecidableEq κ] (m : Matrix ι κ R) (j : κ) :
    cols m (Pi.single j 1) = m.col j := by
  have he : algebraMap A R ∘ Pi.single j 1 = (Pi.single j 1 : κ → R) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [cols_apply, he]
  simp

lemma cols_le_span [Fintype κ] {m : Matrix ι κ R} :
    LinearMap.range (cols m) ≤ span d x ↔ IntM d ((x⁻¹).val * m) := by
  constructor
  · intro h i j
    classical
    have hv := h (LinearMap.mem_range_self (cols m) (Pi.single j 1))
    rw [cols_single] at hv
    exact mem_span.mp hv i
  · rintro h _ ⟨a,rfl⟩
    rw [mem_span, cols_apply, mulVec_mulVec]
    intro i
    exact isInt_sum _ fun j _ => (h i j).mul (isInt_algebraMap _)

lemma span_le : span d x ≤ span d y ↔ SubAt d x y :=
  (sup_le_iff.trans (and_iff_left deep_le_span)).trans cols_le_span

lemma SubAt.span (h : SubAt d x y) : span d x ≤ span d y := span_le.mpr h

variable [Fintype κ]

lemma mulVec_mem_span [DecidableEq κ] (m : Matrix κ ι R) {w : Fr p κ}
    (h : IntM d ((w⁻¹).val * m * x.val)) (hz : z ∈ span d x) :
    m *ᵥ z ∈ span d w := by
  rcases Submodule.mem_sup.mp hz with ⟨_,⟨a,rfl⟩,v,hv,rfl⟩
  rw [cols_apply, mulVec_add, mulVec_mulVec, ← cols_apply]
  exact add_mem (cols_le_span.mpr (by rw [← Matrix.mul_assoc]; exact h) ⟨_,rfl⟩)
    (deep_le_span (deep_mulVec m hv))


lemma cols_lift (m : Matrix ι κ R) (n : Matrix ι κ A)
    (h : ∀ i j, ((x⁻¹).val * m) i j - algebraMap A R (n i j) ∈ ideal p d)
    (a : κ → A) :
    cols m a - cols x.val (n *ᵥ a) ∈ deep p ι d := by
  rw [cols_apply, cols_apply]
  have hv : ((x⁻¹).val * m) *ᵥ (algebraMap A R ∘ a) - (algebraMap A R ∘ (n *ᵥ a)) ∈
      deep p ι d := by
    rw [mem_deep]
    intro i
    rw [Pi.sub_apply, Function.comp_apply]
    simp only [mulVec, dotProduct, map_sum, map_mul, ← Finset.sum_sub_distrib,
      Function.comp_apply, ← sub_mul]
    exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h i j)
  have hz := deep_mulVec x.val hv
  rwa [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul] at hz

lemma span_lift (n : Matrix ι ι A)
    (h : ∀ i j, (x⁻¹ * y).val i j - algebraMap A R (n i j) ∈ ideal p d) :
    span d y =
      (LinearMap.range (Matrix.mulVecLin n)).map (cols x.val) ⊔ deep p ι d := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨a,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨_, ⟨a,rfl⟩,rfl⟩, _,
      cols_lift y.val n h a, add_sub_cancel _ _⟩
  · rintro _ ⟨_, ⟨a,rfl⟩, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨a,rfl⟩, _, neg_mem (cols_lift y.val n h a),
      by rw [neg_sub]; exact add_sub_cancel _ _⟩

variable (g b : GL ι ℚ_[p])

lemma shape_mono : Monotone (shape g b) :=
  fun _ _ h => Submodule.map_mono (Submodule.comap_mono h)

lemma SubAt.raw_le (h : SubAt d x y) : raw g b x d ≤ raw g b y d :=
  shape_mono g b h.span

lemma raw_anti (h : d ≤ e) : raw g b x e ≤ raw g b x d :=
  shape_mono g b (span_anti h)

lemma path_anti (M : ℝ → Fr p ι) : Antitone (path g b M) :=
  fun _ _ h _ => raw_anti g b (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

end OAI.NumberTheory.Langlands.Fr
