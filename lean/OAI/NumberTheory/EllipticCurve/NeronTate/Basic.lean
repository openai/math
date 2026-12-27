module

public import Mathlib.NumberTheory.Height.EllipticCurve
public import OAI.NumberTheory.EllipticCurve.MordellWeilGroup.Lattice
import OAI.LinearAlgebra.BilinearMap.ExtOnAdditiveImage

open Filter Height
open scoped Topology

@[expose] public section

namespace OAI.NumberTheory.EllipticCurve

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)

abbrev LatticeBilinearForm := MordellWeilLattice E →ₗ[ℤ] MordellWeilLattice E →ₗ[ℤ] ℝ

variable [AdmissibleAbsValues k]

/-- Symmetry and the x-height normalization on rational points. -/
def IsNeronTatePairing (b : LatticeBilinearForm E) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ P : E.toAffine.Point,
    Tendsto (fun j : ℕ => ((2 ^ j : ℕ) • P).naiveHeight / 4 ^ j) atTop
      (𝓝 (b (Submodule.Quotient.mk P) (Submodule.Quotient.mk P)))

variable {E}

/-- Uniqueness needs only the height limit and symmetry. -/
theorem IsNeronTatePairing.unique {b b' : LatticeBilinearForm E}
    (h : IsNeronTatePairing E b) (h' : IsNeronTatePairing E b') : b = b' := by
  have inj : Function.Injective (fun z : ℝ => z + z) := by
    simpa only [two_nsmul] using
      (IsAddTorsionFree.nsmul_right_injective (M := ℝ) (by decide : 2 ≠ 0))
  refine OAI.LinearAlgebra.BilinearMap.eq_of_diag_eq_on_spanning_additive_image h.1 h'.1 inj
    (mordellWeilTorsion E).mkQ.toAddMonoidHom ?_ fun p => tendsto_nhds_unique (h.2 p) (h'.2 p)
  change Submodule.span ℤ (Set.range (mordellWeilTorsion E).mkQ) = ⊤
  rw [Set.range_eq_univ.mpr (mordellWeilTorsion E).mkQ_surjective, Submodule.span_univ]

end OAI.NumberTheory.EllipticCurve
