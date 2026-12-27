module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import Mathlib.Analysis.Matrix.PosDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Polar

/-!
# Canonical pairing for an elliptic curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common.EC

variable {K : Type} [Field K] [NumberField K] (E : EC K)

private theorem polar [Places K] :
    Nonempty E.HeightTest ∧ ∃ f : E.Hom E.dual, IsIso f ∧ AV.IsPolarization f ∧
      ∀ t : E.HeightTest, ∃ C, ∀ P a, |t.m * E.height (algebraMap K K)
        P (f.app (algebraMap K K) P) - t.height P a| ≤ C := by
  exact polar_impl E

theorem heightTest_nonempty : Nonempty E.HeightTest := by
  let := Places.canonical K
  exact E.polar.1

private theorem canonical_le {b b' : E.pts K →ₗ[ℤ] E.pts K →ₗ[ℤ] ℝ}
    (h : E.Canonical b) (h' : E.Canonical b') (P : E.pts K) : b P P ≤ b' P P := by
  by_contra! hlt
  obtain ⟨t⟩ := E.heightTest_nonempty
  obtain ⟨C, hC⟩ := h.bounded t
  obtain ⟨D, hD⟩ := h'.bounded t
  have : 0 < t.m * (b P P - b' P P) :=
    mul_pos (by exact_mod_cast t.pos) (sub_pos.mpr hlt)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((C+D) / (t.m * (b P P - b' P P))))
  rw [max_lt_iff, div_lt_iff₀ this] at hn
  have bigger : C+D < (n : ℝ)^2 * (t.m * (b P P - b' P P)) :=
    hn.2.trans (mul_lt_mul_of_pos_right (by nlinarith [hn.1]) this)
  let a : (t.L.fiber (n • P)).Frame := Classical.ofNonempty
  have h₁ := (abs_le.mp (hC _ a)).2
  have h₂ := (abs_le.mp (hD _ a)).1
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h₁ h₂
  linarith only [h₁, h₂, bigger]

theorem canonical_unique {b b' : E.pts K →ₗ[ℤ] E.pts K →ₗ[ℤ] ℝ}
    (h : E.Canonical b) (h' : E.Canonical b') : b = b' := by
  have d (P) : b P P = b' P P := le_antisymm (E.canonical_le h h' P) (E.canonical_le h' h P)
  ext P Q
  have := d (P+Q)
  simp only [map_add, LinearMap.add_apply] at this
  linarith [d P, d Q, h.symm P Q, h'.symm P Q]

theorem canonical_polar [Places K] :
    E.Canonical E.pairing ∧ ∃ f : E.Hom E.dual, IsIso f ∧ AV.IsPolarization f ∧
       ∀ P Q, E.pairing P Q = E.height (algebraMap K K) P (f.app _ Q) := by
  obtain ⟨f, hi, hp, ht⟩ := E.polar.2
  let b := (E.heightBilin (algebraMap K K)).compl₂ (f.app (algebraMap K K)).toIntLinearMap
  have hb : E.Canonical b := ⟨hp.height_symm _, ht⟩
  have he : E.Canonical E.pairing := Classical.epsilon_spec ⟨b, hb⟩
  rw [E.canonical_unique he hb]
  exact ⟨hb, f, hi, hp, fun _ _ ↦ rfl⟩

theorem pairing_canonical : E.Canonical E.pairing := by
  let := Places.canonical K
  exact E.canonical_polar.1

private def polarEquiv (f : E.Hom E.dual) [IsIso f] : E.pts K ≃+ E.dual.pts K where
  toFun := f.app _
  invFun := (inv f).app _
  left_inv x := by rw [← GS.comp_app, IsIso.hom_inv_id]; rfl
  right_inv x := by rw [← GS.comp_app, IsIso.inv_hom_id]; rfl
  map_add' := map_add _

theorem dual_torsCount : E.dual.torsCount = E.torsCount := by
  let := Places.canonical K
  obtain ⟨f, _, -⟩ := E.canonical_polar.2
  exact (card_torsion_eq (E.polarEquiv f)).symm

variable [Places K]

open scoped TensorProduct in
theorem regulator_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → E.pts K} (h : IsMWBasis P) :
    E.regulator = (Matrix.of fun i j ↦ E.pairing (P i) (P j)).det := by
  obtain ⟨f, _, hp, hf⟩ := E.canonical_polar.2
  rw [E.regulator_eq h (h.map (E.polarEquiv f))]
  suffices 0 < (Matrix.of fun i j ↦ E.pairing (P i) (P j)).det by
    simp only [hf] at *
    exact abs_of_pos this
  let i := algebraMap K K
  let b : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] E.pts K) :=
    (E.heightPair i ℝ).compl₂ ((f.app i).toIntLinearMap.baseChange ℝ)
  have bm : b.toMatrix (h.baseChange ℝ) = Matrix.of fun i j ↦ E.pairing (P i) (P j) := by
    ext x y
    rw [Matrix.of_apply, hf, b.toMatrix_apply, h.baseChange_apply ℝ, h.baseChange_apply ℝ]
    unfold b
    rw [ LinearMap.compl₂_apply, LinearMap.baseChange_tmul,
      E.heightPair_tmul_tmul, one_mul, one_mul]
    rfl
  have bs : b.IsSymm := by
    rw [← b.isSymm_toMatrix_iff_isSymm (h.baseChange ℝ), bm]
    exact Matrix.IsSymm.ext (fun _ _ ↦ E.pairing_canonical.symm ..)
  rw [← bm]
  apply Matrix.PosDef.det_pos
  rw [← b.posDef_toQuadraticMap_iff_matrix _ bs]
  exact fun _ hx ↦ E.heightPair_pos i hp hx


/-- Rewrite arithmetic constant intrinsically on the elliptic curve. -/
theorem B_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → E.pts K} (h : IsMWBasis P) :
    E.B = E.period * (Matrix.of fun i j ↦ E.pairing (P i) (P j)).det * Nat.card E.Sha /
      (E.torsCount : ℝ)^2 * (∏ᶠ v, E.tamagawa v : ℕ) := by
  rw [AV.B, E.regulator_eq_det h, E.dual_torsCount, sq]

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
