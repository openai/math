module

public import OAI.NumberTheory.Langlands.MGL.Split
import OAI.NumberTheory.Langlands.AdeleStrongApproximation
import OAI.MeasureTheory.Langlands.LatticeDomain.StrictDomain
import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
import OAI.NumberTheory.Langlands.AdelicScale
import OAI.NumberTheory.Langlands.MGL.Unimodular

/-!
# An adelic Minkowski lemma
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Matrix
open scoped ENNReal Pointwise

namespace Adele

open MeasureTheory.Langlands

variable (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]

/-- A fixed compact set meets every row lattice of determinant modulus 1
away from the origin. This follows immediately by Blichfeldt. -/
theorem minkowski :
    ∃ C : Set (Fin n → Adele K), IsCompact C ∧
      ∀ g : MGL n (Adele K), MGL.detNorm g = 1 →
        ∃ ξ : Fin n → K, ξ ≠ 0 ∧ (algebraMap K _ ∘ ξ) ᵥ* g.val ∈ C := by
  let μ : Measure (Fin n → Adele K) := Measure.addHaar
  obtain ⟨D, fd, -, cD⟩ := LatticeDomain.exists_domain (latticePi K (Fin n)) μ
  let e := latticePiEquiv K (Fin n)
  have := countable_numberField K
  have := e.surjective.countable
  have pD := fd.measure_ne_zero (NeZero.ne μ)
  have le : μ D ≤ μ (closure D) := measure_mono subset_closure
  -- Enlarge by a fixed dilation.
  let h := MGL.split n K (.ofAdd 1)
  have det : 1 < ENNReal.ofReal (MGL.detNorm h) := by simp [h, MGL.detNorm_split]
  let S := (· ᵥ* h.val) '' closure D
  have cS : IsCompact S := cD.image (continuous_id.matrix_vecMul continuous_const)
  have lt : μ D < μ S := by
    unfold S
    rw [(MGL.jacobian_vecMul μ h).image]
    refine le.trans_lt ?_
    simpa using ENNReal.mul_lt_mul_left (ne_zero_of_lt (lt_of_lt_of_le
      (pos_iff_ne_zero.mpr pD) le)) cD.measure_lt_top.ne det
  refine ⟨_, (cS.prod cS).image continuous_sub, fun g hg => ?_⟩
  have J := MGL.jacobian_vecMul μ g
  obtain ⟨x, hx, y, hy, a, ha, eq⟩ := fd.exists_ne_zero_vadd_eq
    (J.emb.measurable cS.measurableSet).nullMeasurableSet (by
      rwa [J.preimage, hg, inv_one, ENNReal.ofReal_one, one_mul])
  obtain ⟨ξ, rfl⟩ := e.surjective a
  refine ⟨ξ, (by rintro rfl; exact ha (map_zero e)), ⟨(y ᵥ* g.val, x ᵥ* g.val), ⟨hy, hx⟩, ?_⟩⟩
  change y ᵥ* g.val - x ᵥ* g.val = _
  have : y - x = algebraMap K _ ∘ ξ :=
    (sub_eq_iff_eq_add.mpr eq.symm).trans (latticePiEquiv_val ..)
  rw [← Matrix.sub_vecMul, this]

end Adele
end OAI.NumberTheory.Langlands
