module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Dome
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Tower

open Module _root_.Representation Representation BSD.P6.LocalEps.GaleSlope

variable {p : Nat.Primes} (K L : Base p)
  [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

private lemma le : L.iota.toMonoidHom.range ≤ K.iota.toMonoidHom.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,K.iota_res L (K.le L) x⟩

private lemma idx : K.iota.toMonoidHom.range.index = finrank ℚ_[p] K := by
  rw [← K.restrict_prolong_base]; exact GalAbs.index_range_restrict _

theorem permCount_tower (h : localRam K L = 1) (g : Gp p) (hg : g ∈ localInertia ℚ_[p]) :
    permCount L.iota.toMonoidHom.range g = finrank K L * permCount K.iota.toMonoidHom.range g := by
  rw [perm_tower (le K L), mul_comm]
  · have := K.tower₂ L.toEmbedded
    congr 1
    apply mul_right_cancel₀ (finrank_pos (R := ℚ_[p]) (M := K)).ne'
    rw [mul_comm (finrank K L), finrank_mul_finrank, ← idx K, ← idx L,
      Subgroup.relIndex_mul_index (le K L)]
  · rintro x ⟨τ,hτ⟩
    have ht : τ ∈ localInertia K := by
      rw [← K.iota_mem_inertia, show K.iota τ = _ from hτ, ← mul_assoc]
      exact (inferInstance : (localInertia ℚ_[p]).Normal).conj_mem' _ hg _
    obtain ⟨y,rfl⟩ := (K.inertia_le_range_res_iff L).mpr h ht
    exact ⟨y,(K.iota_res L (K.le L) y).symm.trans hτ⟩

private lemma realize (M : Dome p) (hk : M.q.ker ≤ K.iota.toMonoidHom.range) :
    ∃ f : M.G → ℚ, M.cost f = K.discVal ∧
      ∀ g, f (M.q g) = permCount K.iota.toMonoidHom.range g := by
  let H := K.iota.toMonoidHom.range.map M.q
  have hH : H.comap M.q = K.iota.toMonoidHom.range := by
    rw [Subgroup.comap_map_eq, sup_of_le_left hk]
  exact ⟨_,M.cost_perm K H hH,fun g => by rw [← perm_comap M.q M.surj, hH]⟩

theorem discVal_tower (h : localRam K L = 1) :
    L.discVal = finrank K L * K.discVal := by
  obtain ⟨M,hM⟩ := Dome.exists_dome (L.openEmbedding_iota.isOpen_range.mem_nhds
    (L.iota.toMonoidHom.range.one_mem))
  obtain ⟨f,hf,hf'⟩ := realize L M hM
  obtain ⟨a,ha,ha'⟩ := realize K M (fun _ ht => le K L (hM ht))
  have e : M.cost f = M.cost (finrank K L • a) := by
    apply M.cost_congr
    intro g hg
    rw [hf', permCount_tower K L h g hg, Nat.cast_mul, Pi.smul_apply, ha', nsmul_eq_mul]
  rw [hf, map_nsmul, ha, nsmul_eq_mul] at e
  exact_mod_cast e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Tower
