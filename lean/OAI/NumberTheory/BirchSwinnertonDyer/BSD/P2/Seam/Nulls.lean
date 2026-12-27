module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Twist geometry null subgroup for seams; energy on seams

The nullity used for twisting is precisely vanishing of packet data, equivalently
zero spectral energy.
-/

namespace Seam

def nullModule : Submodule ℝ Seam := Profile.nulls.comap inclusion

instance : Nulls Seam where
  subgroup := nullModule.toAddSubgroup

variable {p q : Seam}

lemma mem_nulls : p ∈ nulls Seam ↔ p.IsNull := Iff.rfl

lemma rev_mem_nulls : rev p ∈ nulls Seam ↔ p ∈ nulls Seam :=
  Profile.isNull_transpose_iff

lemma smul_mem_nulls (c : ℝ) (hp : p ∈ nulls Seam) : c • p ∈ nulls Seam :=
  nullModule.smul_mem c hp

lemma energy_eq_zero : p.energy = 0 ↔ p ∈ nulls Seam := p.bv.energy_eq_zero

lemma energy_eq_of_sub_mem_nulls (h : p - q ∈ nulls Seam) : p.energy = q.energy :=
  Profile.IsNull.energy_eq h

variable (p q)

/-- Polarization identity as a bilinear map. -/
def crossLinear : Seam →ₗ[ℝ] Seam →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q => p.cross q
      map_add' _ _ := p.bv.cross_add_right (bv _) (bv _)
      map_smul' _ _ := p.bv.cross_smul_right (bv _) _ }
  map_add' p q := LinearMap.ext fun r => p.bv.cross_add_left q.bv r.bv
  map_smul' c p := LinearMap.ext fun q => p.bv.cross_smul_left q.bv c

lemma crossLinear_apply : crossLinear p q = p.cross q := rfl
lemma crossLinear_comm : crossLinear p q = crossLinear q p := Profile.cross_comm ..
lemma crossLinear_self : crossLinear p p = 2 * p.energy := Profile.cross_self _

lemma abs_crossLinear_le :
    |crossLinear p q| ≤ 2 * √(p.energy) * √(q.energy) := p.bv.abs_cross_le q.bv

lemma ker_crossLinear : LinearMap.ker crossLinear = nullModule := by
  ext r
  change crossLinear r = 0 ↔ r ∈ nulls Seam
  rw [← energy_eq_zero]
  constructor
  · intro hr
    have : 2 * r.energy = 0 := by rw [← crossLinear_self, hr, LinearMap.zero_apply]
    linarith
  · intro hr
    ext s
    have h := abs_crossLinear_le r s
    rw [hr, Real.sqrt_zero, mul_zero, zero_mul] at h
    exact abs_nonpos_iff.mp h

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
