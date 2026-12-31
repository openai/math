module

public import OAI.NumberTheory.Langlands.MGL.Congruence
public import OAI.NumberTheory.Langlands.MaxKBlocks

/-!
# Principal congruence subgroups, blocks and contraction

Level compatibility with blocks. Estimates of diagonal conjugation: in particular if
the absolute values of the diagonal entries are constant within blocks and nondecreasing
from block to block then conjugation preserves level on the upper parabolic. On just
the unipotent radical, only ratios across blocks matter.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Matrix
open MGL

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K]

lemma MGL.contragredient_mem_congrK {g : MGL n K} (h : g ∈ congrK n K m) :
    contragredient g ∈ congrK n K m :=
  transpose_mem_congrK ((congrK n K m).inv_mem h)

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma proj_mem_congrK (g : s.parabolic K) (hg : g.val ∈ congrK n K m) (i : ι) :
    s.proj g i ∈ congrK (s.size i) K m := by
  rw [mem_congrK] at hg ⊢
  refine ⟨s.proj_mem_maxK _ hg.1 i, fun x y ↦ ?_⟩
  simpa [proj_apply, Matrix.one_apply] using hg.2 (s.coord i x) (s.coord i y)

lemma lowerProj_mem_congrK (g : s.lower K) (hg : g.val ∈ congrK n K m) (i : ι) :
    s.lowerProj g i ∈ congrK (s.size i) K m := by
  rw [lowerProj_def]
  apply contragredient_mem_congrK
  apply s.proj_mem_congrK
  rw [coe_lowerEquiv]
  exact contragredient_mem_congrK hg

lemma block_mem_congrK (a : ∀ i, MGL (s.size i) K) :
    s.block a ∈ congrK n K m ↔ ∀ i, a i ∈ congrK (s.size i) K m := by
  constructor
  · intro h
    simpa using s.proj_mem_congrK (s.blockP a) h
  · intro h
    simp only [mem_congrK, block_mem_maxK] at h ⊢
    refine ⟨fun i ↦ (h i).1, fun i j ↦ ?_⟩
    obtain ⟨k, x, rfl⟩ := s.exists_coord i
    obtain ⟨l, y, rfl⟩ := s.exists_coord j
    by_cases hk : k = l
    · subst l
      simpa [block_apply, Matrix.one_apply] using (h k).2 x y
    · simp [block_apply_of_ne _ _ hk, s.coord_ne_of_ne hk]

lemma mul_block_mem_congrK {u : MGL n K} (hu : u ∈ s.unipotent K)
    (a : ∀ i, MGL (s.size i) K) :
    u * s.block a ∈ congrK n K m ↔ u ∈ congrK n K m ∧ ∀ i, a i ∈ congrK (s.size i) K m := by
  constructor
  · intro h
    obtain ⟨hp, he⟩ := s.mem_unipotent_iff_exists.mp hu
    have hh := s.proj_mem_congrK (m := m) (⟨u,hp⟩ * s.blockP a) (by exact h)
    rw [map_mul, he, one_mul, proj_blockP] at hh
    exact ⟨((congrK ..).mul_mem_cancel_right ((s.block_mem_congrK a).mpr hh)).mp h, hh⟩
  · rintro ⟨h, ha⟩
    exact (congrK ..).mul_mem h ((s.block_mem_congrK a).mpr ha)

end Blocks

namespace MGL

lemma diagProj_mem_congrK (g : borel n K) (hg : g.val ∈ congrK n K m) :
    diag (diagProj g) ∈ congrK n K m := by
  rw [diag_mem_congrK]
  intro i
  exact ⟨norm_diagProj_of_mem_maxK g (congrK_le_maxK hg) i,
    by simpa using (mem_congrK.mp hg).2 i i⟩

lemma mul_diag_mem_congrK {u : MGL n K} (hu : u ∈ unip n K) (a : Fin n → Kˣ) :
    u * diag a ∈ congrK n K m ↔ u ∈ congrK n K m ∧ diag a ∈ congrK n K m := by
  constructor
  · intro h
    let v : borel n K := ⟨u, unip_le_borel hu⟩
    have he := (mem_unip_iff_diagProj v).mp hu
    have hh := diagProj_mem_congrK (m := m) (v * ⟨_, diag_mem_borel a⟩) (by exact h)
    rw [map_mul, he, one_mul, diagProj_diag] at hh
    exact ⟨((congrK ..).mul_mem_cancel_right hh).mp h, hh⟩
  · exact fun h ↦ (congrK ..).mul_mem h.1 h.2

lemma mem_congrK_of_det {g : MGL n K} (hd : ‖(det g : K)‖ = 1)
    (h : ∀ i j, ‖(g.val - 1) i j‖ ≤ ‖(uniformizer K : K)‖ ^ m) :
    g ∈ congrK n K m := by
  rw [mem_congrK_norm, mem_maxK_iff_det]
  refine ⟨⟨fun i j ↦ ?_, hd⟩, h⟩
  rw [← sub_add_cancel g.val 1, Matrix.add_apply]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((h i j).trans
    (pow_le_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K).le)) ?_)
  rw [Matrix.one_apply]; split <;> simp

/-- Entrywise criterion for diagonal conjugation to land in the congruence subgroup. -/
lemma diag_conj_mem_congrK {g : MGL n K} (hd : ‖(det g : K)‖ = 1) (a : Fin n → Kˣ)
    (h : ∀ i j, (g.val - 1) i j ≠ 0 →
      (‖(a i : K)‖ / ‖(a j : K)‖) * ‖(g.val - 1) i j‖ ≤ ‖(uniformizer K : K)‖ ^ m) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K m := by
  apply mem_congrK_of_det
  · rwa [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  · have he : (diag a * g * (diag a)⁻¹).val - 1 =
        (diag a).val * (g.val - 1) * (diag a)⁻¹.val := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
      rfl
    rw [he, ← map_inv]
    intro i j
    rw [val_diag, val_diag, Matrix.mul_diagonal, Matrix.diagonal_mul,
      norm_mul, norm_mul, mul_right_comm, Pi.inv_apply, Units.val_inv_eq_inv_val,
      norm_inv, ← div_eq_mul_inv]
    by_cases hz : (g.val - 1) i j = 0
    · rw [hz, norm_zero, mul_zero]; positivity
    · exact h i j hz

lemma diag_contract {g : MGL n K} (hg : g ∈ congrK n K m) (a : Fin n → Kˣ) (l : ℕ)
    (ha : ∀ i j, (g.val - 1) i j ≠ 0 →
      ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K (m+l) := by
  apply diag_conj_mem_congrK (norm_det_of_mem_maxK (congrK_le_maxK hg))
  intro i j h
  rw [pow_add, mul_comm (‖(uniformizer K : K)‖ ^ m)]
  exact mul_le_mul ((div_le_iff₀ (norm_pos_iff.mpr (a j).ne_zero)).mpr (ha i j h))
    ((mem_congrK_norm.mp hg).2 i j) (norm_nonneg _) (by positivity)

end MGL

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {g : MGL n K} {a : Fin n → Kˣ} {l : ℕ}

lemma contract_parabolic (hg : g ∈ s.parabolic K) (hc : g ∈ congrK n K m)
    (ha : ∀ i j, s.idx i ≤ s.idx j → ‖(a i : K)‖ ≤ ‖(a j : K)‖) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K m := by
  apply diag_contract hc a 0
  intro i j h
  rw [pow_zero, one_mul]
  refine ha _ _ (le_of_not_gt fun e ↦ h ?_)
  rw [Matrix.sub_apply, s.mem_parabolic.mp hg e, Matrix.one_apply_ne
    (ne_of_apply_ne s.idx e.ne'), sub_self]

lemma contract_lower (hg : g ∈ s.lower K) (hc : g ∈ congrK n K m)
    (ha : ∀ i j, s.idx j ≤ s.idx i → ‖(a i : K)‖ ≤ ‖(a j : K)‖) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K m := by
  apply diag_contract hc a 0
  intro i j h
  rw [pow_zero, one_mul]
  refine ha _ _ (le_of_not_gt fun e ↦ h ?_)
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_apply_ne s.idx e.ne), sub_zero]
  exact s.mem_parabolic.mp (s.mem_lower_iff_transpose.mp hg) e

lemma contract_unipotent (hg : g ∈ s.unipotent K) (hc : g ∈ congrK n K m)
    (ha : ∀ i j, s.idx i < s.idx j → ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K (m+l) := by
  apply diag_contract hc
  intro i j h
  refine ha _ _ (lt_of_not_ge fun e ↦ h ?_)
  rw [Matrix.sub_apply, s.mem_unipotent.mp hg e, sub_self]

lemma contract_lowerUnipotent (hg : g ∈ s.lowerUnipotent K) (hc : g ∈ congrK n K m)
    (ha : ∀ i j, s.idx j < s.idx i → ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) :
    diag a * g * (diag a)⁻¹ ∈ congrK n K (m+l) := by
  apply diag_contract hc
  intro i j h
  refine ha _ _ (lt_of_not_ge fun e ↦ h ?_)
  have he := s.mem_unipotent.mp (s.mem_lowerUnipotent_iff_transpose.mp hg) e
  simpa [sub_eq_zero, Matrix.one_apply, @eq_comm _ j i] using he

end Blocks
end OAI.NumberTheory.Langlands
