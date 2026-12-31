module

public import OAI.NumberTheory.Langlands.CongruenceBlocks

import OAI.NumberTheory.Langlands.MGL.Elimination
import OAI.NumberTheory.Langlands.Decompose

/-!
# Iwahori factorization for principal congruence subgroups

At positive level, every element factors into upper unipotent radical, Levi and lower
unipotent radical elements of the same level; both orders work.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open MGL

variable {n m : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma iwahori (hm : 0 < m) {g : MGL n K} (hg : g ∈ congrK n K m) :
    ∃ (u : s.unipotent K) (a : ∀ i, MGL (s.size i) K) (v : s.lowerUnipotent K),
      u.val ∈ congrK n K m ∧ (∀ i, a i ∈ congrK (s.size i) K m) ∧ v.val ∈ congrK n K m ∧
      g = u.val * s.block a * v.val := by
  obtain ⟨b, w, hb, hw, rfl⟩ := iwahori_borel hm hg
  obtain ⟨u, hu, a, ha⟩ := s.exists_mul_block (s.borel_le_parabolic b.prop)
  obtain ⟨v, hv, d, hd⟩ := s.exists_mul_block (s.borel_le_parabolic (unip_le_borel w.prop))
  rw [← ha, s.mul_block_mem_congrK hu] at hb
  rw [← hd, s.mul_block_mem_congrK hv] at hw
  let d' := fun i ↦ transpose (d i)

  have hv' : transpose v ∈ s.lowerUnipotent K := by
    rwa [s.mem_lowerUnipotent_iff_transpose, transpose_transpose]
  refine ⟨⟨u,hu⟩, a * d', ⟨_,hv'⟩, hb.1, fun i ↦ ?_, transpose_mem_congrK hw.1, ?_⟩
  · exact (congrK ..).mul_mem (hb.2 i) (transpose_mem_congrK (hw.2 i))
  · rw [← ha, ← hd, transpose_mul, transpose_block, map_mul]
    simp only [d', mul_assoc]

lemma iwahori_lower (hm : 0 < m) {g : MGL n K} (hg : g ∈ congrK n K m) :
    ∃ (v : s.lowerUnipotent K) (a : ∀ i, MGL (s.size i) K) (u : s.unipotent K),
      v.val ∈ congrK n K m ∧ (∀ i, a i ∈ congrK (s.size i) K m) ∧ u.val ∈ congrK n K m ∧
      g = v.val * s.block a * u.val := by
  obtain ⟨u, a, v, hu, ha, hv, h⟩ := s.iwahori hm ((congrK ..).inv_mem hg)
  exact ⟨v⁻¹, a⁻¹, u⁻¹, (congrK ..).inv_mem hv, fun i ↦ (congrK ..).inv_mem (ha i),
    (congrK ..).inv_mem hu, by simpa [mul_assoc] using congrArg Inv.inv h⟩

lemma iwahori_unipotent_mul_lower (hm : 0 < m) {g : MGL n K} (hg : g ∈ congrK n K m) :
    ∃ (u : s.unipotent K) (p : s.lower K),
      u.val ∈ congrK n K m ∧ p.val ∈ congrK n K m ∧ g = u.val * p.val := by
  obtain ⟨u, a, v, hu, ha, hv, rfl⟩ := s.iwahori hm hg
  have hv' : v.val ∈ s.lower K := by
    rw [s.mem_lower_iff_transpose]
    exact s.unipotent_le_parabolic (s.mem_lowerUnipotent_iff_transpose.mp v.prop)
  exact ⟨u, ⟨_, (s.lower _).mul_mem (s.block_mem_lower a) hv'⟩, hu,
    (congrK ..).mul_mem ((s.block_mem_congrK _).mpr ha) hv, mul_assoc ..⟩

lemma iwahori_parabolic_mul_lowerUnipotent (hm : 0 < m) {g : MGL n K}
    (hg : g ∈ congrK n K m) :
    ∃ (p : s.parabolic K) (v : s.lowerUnipotent K),
      p.val ∈ congrK n K m ∧ v.val ∈ congrK n K m ∧ g = p.val * v.val := by
  obtain ⟨u, a, v, hu, ha, hv, rfl⟩ := s.iwahori hm hg
  exact ⟨⟨_, (s.parabolic _).mul_mem (s.unipotent_le_parabolic u.prop)
    (s.block_mem_parabolic a)⟩, v, (congrK ..).mul_mem hu ((s.block_mem_congrK _).mpr ha),
    hv, rfl⟩

end OAI.NumberTheory.Langlands.Blocks
