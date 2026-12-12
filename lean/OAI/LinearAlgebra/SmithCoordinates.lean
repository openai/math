module

public import OAI.NumberTheory.ModulusFactorization
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Smith coordinates for modular submodules

Reduce an integer lattice to Smith normal form to express its image in the modular
module as a product of scalar subgroups after a change of basis.
-/

@[expose] public noncomputable section
namespace OAI.LinearAlgebra


open Matrix Module
open OAI.NumberTheory (ModulusFactorization rescaleZMod)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A basis with cutoffs. -/
structure SmithCoordinates (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  basis : GL I (ZMod n)
  cut : I → ModulusFactorization n

namespace SmithCoordinates

variable {n : ℕ} (d : SmithCoordinates n I)

/-- Generator: diagonal followed by change of basis. -/
def gen : Matrix I I (ZMod n) :=
  d.basis.val * diagonal (fun j ↦ ((d.cut j).b : ZMod n))

variable [NeZero n]

lemma card_range : Nat.card (LinearMap.range d.gen.mulVecLin) = ∏ j, (d.cut j).a := by
  let g : (∀ j, ZMod (d.cut j).a) → (I → ZMod n) :=
    fun x ↦ d.basis.val *ᵥ (fun j ↦ rescaleZMod n (x j))
  have gm (x : I → ZMod n) : g (fun j ↦ (d.cut j).residue (x j)) = d.gen.mulVecLin x := by
    rw [gen, mulVecLin_apply, ← mulVec_mulVec]
    unfold g
    congr 1
    funext j
    rw [OAI.NumberTheory.ModulusFactorization.up_residue, mulVec_diagonal]
  have gi : Function.Injective g := by
    intro x y h
    have := congrArg (d.basis⁻¹.val *ᵥ ·) h
    simp only [g, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
    exact funext fun j ↦ (d.cut j).injective_up (congrFun this j)
  have im : Set.range g = ↑(LinearMap.range d.gen.mulVecLin) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      choose z hz using fun j ↦ (d.cut j).surjective_residue (y j)
      exact ⟨z, (gm z).symm.trans (congrArg g (funext hz))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, gm y⟩
  rw [← SetLike.coe_sort_coe, ← im, Nat.card_range_of_injective gi,
    Nat.card_pi]
  simp

private lemma integral (P : Submodule ℤ (I → ℤ)) (hp : ∀ x, (n : ℤ) • x ∈ P) :
    ∃ G : GL I ℤ, ∃ f : I → ModulusFactorization n, ∀ x,
      x ∈ P ↔ ∃ y : I → ℤ, x = G.val *ᵥ (fun j ↦ (f j).b * y j) := by
  let k : (I → ℤ) →ₗ[ℤ] P :=
    ((n : ℤ) • LinearMap.id).codRestrict P hp
  have hi : Function.Injective k := by
    intro x y h
    have h' : (n : ℤ) • x = (n : ℤ) • y := congrArg Subtype.val h
    funext j
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne _)) (congrFun h' j)
  obtain ⟨b, c, d, hd⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ I)
    (P.finrank_le.antisymm (LinearMap.finrank_le_finrank_of_injective hi))
  let e := b.equivFun.symm
  have he (y : I → ℤ) :
      (d.equivFun.symm y : I → ℤ) = e (fun j ↦ c j * y j) := by
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    unfold e
    rw [Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Submodule.coe_smul_of_tower, hd, ← mul_smul, mul_comm]
  have mem (x : I → ℤ) : x ∈ P ↔ ∃ y : I → ℤ, x = e (fun j ↦ c j * y j) := by
    constructor
    · intro hx
      exact ⟨d.equivFun ⟨x,hx⟩, by rw [← he, LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      rw [← he]
      exact Subtype.property _
  have hc (j : I) : (c j).natAbs ∣ n := by
    obtain ⟨y, hy⟩ := (mem _).mp (hp (e (fun _ ↦ 1)))
    rw [← map_smul] at hy
    have := congrFun (e.injective hy) j
    rw [Pi.smul_apply, smul_eq_mul, mul_one] at this
    simpa using Int.natAbs_dvd_natAbs.mpr (show c j ∣ n from ⟨_, this⟩)
  let f (j) : ModulusFactorization n :=
    ⟨n / (c j).natAbs, _, Nat.div_mul_cancel (hc j)⟩
  let G := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have g (x) : G.val *ᵥ x = e x :=
    LinearMap.toMatrix'_mulVec e.toLinearMap x
  refine ⟨G, f, fun x ↦ ?_⟩
  simp only [mem, g, f]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun j ↦ (c j).sign * y j, ?_⟩
    congr 1
    funext j
    rw [← mul_assoc, mul_comm _ (Int.sign _), Int.natCast_natAbs, Int.sign_mul_abs]
  · rintro ⟨y, rfl⟩
    refine ⟨fun j ↦ (c j).sign * y j, ?_⟩
    congr 1
    funext j
    rw [← mul_assoc, mul_comm _ (Int.sign _), Int.sign_mul_self]

lemma exists_gen (P : Submodule (ZMod n) (I → ZMod n)) :
    ∃ d : SmithCoordinates n I, LinearMap.range d.gen.mulVecLin = P := by
  let p := Int.castRingHom (ZMod n)
  let q : (I → ℤ) →ₗ[ℤ] (I → ZMod n) :=
    AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun x j ↦ p (x j)) (fun _ _ ↦ funext fun _ ↦ map_add ..))
  have qsur : Function.Surjective q := fun x ↦
    ⟨fun j ↦ (x j).val, funext fun j ↦ by
      change p ((x j).val : ℤ) = x j
      simp⟩
  let S := Submodule.comap q (P.restrictScalars ℤ)
  have hs (x) : (n : ℤ) • x ∈ S := by
    suffices q ((n : ℤ) • x) = 0 from
      Submodule.mem_comap.mpr (by rw [this]; exact Submodule.zero_mem _)
    funext j
    change p ((n : ℤ) * x j) = 0
    simp
  obtain ⟨G, f, m⟩ := integral S hs
  let d : SmithCoordinates n I := ⟨GeneralLinearGroup.map p G, f⟩
  have key (y : I → ℤ) :
      q (G.val *ᵥ (fun j ↦ (f j).b * y j)) = d.gen.mulVecLin (q y) := by
    rw [gen, mulVecLin_apply, ← mulVec_mulVec]
    have em (z) : q (G.val *ᵥ z) = d.basis.val *ᵥ q z :=
      funext (p.map_mulVec G.val z)
    rw [em]
    congr 1
    funext j
    rw [mulVec_diagonal]
    change p ((f j).b * y j) = _
    rw [map_mul, map_natCast]
    rfl
  refine ⟨d, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := qsur y
    rw [← key]
    exact (m _).mpr ⟨y, rfl⟩
  · intro z hz
    obtain ⟨z, rfl⟩ := qsur z
    obtain ⟨y, rfl⟩ := (m _).mp hz
    exact ⟨_, (key y).symm⟩

end SmithCoordinates
end OAI.LinearAlgebra
