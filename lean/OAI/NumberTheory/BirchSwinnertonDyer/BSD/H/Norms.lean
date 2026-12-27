module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable {F : Type} [Field F] [NumberField F] [Places F]

/-- Finite-place weight normalized by the field degree. -/
def wf (v : FPlace F) : ℝ := (v.localDegree : ℝ) / Module.finrank ℚ F

/-- Infinite-place weight normalized by the field degree. -/
def wi (v : IPlace F) : ℝ := (v.localDegree : ℝ) / Module.finrank ℚ F

def arch : (IPlace F → ℝ) →ₗ[ℝ] ℝ := ∑ᶠ v, wi v • LinearMap.proj v

lemma wf_pos (v : FPlace F) : 0 < wf v :=
  div_pos (by exact_mod_cast v.localDegree_pos)
    (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))

lemma wi_pos (v : IPlace F) : 0 < wi v :=
  div_pos (by exact_mod_cast v.localDegree_pos)
    (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))

lemma arch_eq [Fintype (IPlace F)] (f : IPlace F → ℝ) :
    arch f = ∑ v, wi v * f v := by
  simp [arch, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

lemma arch_mono : Monotone (arch (F := F)) := by
  cases nonempty_fintype (IPlace F)
  intro f g h
  rw [arch_eq, arch_eq]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (wi_pos _).le

lemma sum_wi [Fintype (IPlace F)] : ∑ v : IPlace F, wi v = 1 := by
  unfold wi
  have hn : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, ← Nat.cast_sum]
  simp_rw [IPlace.localDegree_eq_mult, IPlace.toInfinite]
  rw [Equiv.sum_comp, NumberField.InfinitePlace.sum_mult_eq, div_self hn.ne']

@[simp] lemma arch_const (c : ℝ) : arch (F := F) (fun _ => c) = c := by
  cases nonempty_fintype (IPlace F)
  rw [arch_eq, ← Finset.sum_mul, sum_wi, one_mul]

lemma arch_continuous : Continuous (arch (F := F)) := by
  cases nonempty_fintype (IPlace F)
  change Continuous (fun f : IPlace F → ℝ => arch f)
  simp_rw [arch_eq]
  fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
