module

public import OAI.AlgebraicTopology.FaceSystem.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.Torsion.Free

/-! Vanishing over the rationals and over cyclic coefficient rings implies integral vanishing. -/

namespace OAI

@[expose] public section

/-!
# Integral vanishing in low degrees from modular/rational
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.FaceSystem
open AugmentedComplex Function LinearMap
universe u v w
variable {k : Type u} [CommRing k]
variable (A : FaceSystem.{v}) {n : ℕ} (K : Type w) [CommRing K]
open Finsupp
section
variable {K}
variable (f : k →+* K)
def lin : k →ₛₗ[f] K := { f with map_smul' := fun x y => map_mul f x y }

def changeCoefficients (n) : (A.chain k).M n →ₛₗ[f] (A.chain K).M n := mapRange.linearMap (lin f)

lemma changeCoefficients_basis (a : A.C n) : changeCoefficients A f n
    (basisVector a) = basisVector a := by
 change mapRange (lin f) ((lin f).map_zero) (single a 1) = single a _
 rw [mapRange_single]; exact congrArg _ f.map_one
lemma changeCoefficients_comm (x : (A.chain k).M (n+1)) : (A.chain K).d
    (changeCoefficients A f _ x) = changeCoefficients A f _ ((A.chain k).d x) := by
 let p := (A.chain K).d.comp (changeCoefficients A f (n+1)); let q := (changeCoefficients A f n).comp (A.chain k).d
 refine DFunLike.congr_fun (show p = q from ?_) x
 have J (a : A.C (n+1)) : p (basisVector a) = q (basisVector a) := by
   dsimp only [p, q]; rw [LinearMap.comp_apply, LinearMap.comp_apply, changeCoefficients_basis, d_basis, d_basis, map_sum]; simp [map_smulₛₗ, changeCoefficients_basis]
 apply lhom_ext ; intro a r
 rw [show single a r = r • single a (1 : k) by simp]; exact (map_smulₛₗ p r _).trans ((congrArg _ (J a)).trans (map_smulₛₗ q r _).symm)
lemma cycle_changeCoefficients {x : (A.chain k).M n} (h : (A.chain k).Cycle x) :
    (A.chain K).Cycle (changeCoefficients A f _ x) := by
 cases n with | zero => exact Cycle.degree_zero _ | succ n => apply (Cycle.iff_d_eq_zero _).mpr; rw [changeCoefficients_comm, (Cycle.iff_d_eq_zero _).mp h, map_zero]
end

-- integer multiples
lemma surjective_mod (r : ℕ) (y : (A.chain (ZMod r)).M n) : ∃ x, changeCoefficients A
    (Int.castRingHom (ZMod r)) _ x = y := by
 change y ∈ Set.range (@mapRange (A.C n) _ _ _ _ (lin (Int.castRingHom (ZMod r))) (map_zero _))
 rw [range_mapRange]; exact fun i => ZMod.intCast_surjective _
lemma divisible_of_mod_zero (r : ℕ) {x : (A.chain ℤ).M n}
    (e : changeCoefficients A (Int.castRingHom (ZMod r)) _ x = 0) :
   ∃ z : (A.chain ℤ).M n, (r : ℤ) • z = x := by
 have J (i : A.C n) := DFunLike.congr_fun (F := A.Chains (ZMod r) n) e i
 let f (x : ℤ) := (r : ℤ)*x
 let l := Finsupp.mapRange (α := A.C n) f (show f 0 = 0 from mul_zero _)
 have L : x ∈ Set.range l := by
   rw [show l = mapRange _ _ from rfl, range_mapRange]
   intro i
   obtain ⟨z, p⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp (show (((show A.Chains ℤ n from x) i : ℤ) : ZMod r) = 0 from J i); exact ⟨z, p.symm⟩
 obtain ⟨z, rfl⟩ := L; exact ⟨z, rfl⟩

lemma cancel (r : ℕ) (hr : 0<r) {x y : (A.chain ℤ).M n} (h : (r : ℤ) • x = (r : ℤ) • y) :
    x = y := Finsupp.ext (fun i => smul_right_injective _ (show (r : ℤ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hr) (show (r : ℤ) • (show A.Chains ℤ n from x) i = (r : ℤ) • (show A.Chains ℤ n from y) i from DFunLike.congr_fun (F := A.Chains ℤ n) h i))
lemma boundary_of_multiple (r) (hr : 0<r) (h : (A.chain (ZMod r)).Vanishes (n+1))
    {x : (A.chain ℤ).M n} (w : (A.chain ℤ).IsBoundary ((r : ℤ) • x)) : (A.chain ℤ).IsBoundary x := by
 obtain ⟨y, hy⟩ := w; let l := changeCoefficients A (Int.castRingHom (ZMod r)); obtain ⟨U, V⟩ := h (l _ y) ((Cycle.iff_d_eq_zero _).mpr (by dsimp only [l]; rw [changeCoefficients_comm, hy, map_smulₛₗ]; simp))
 obtain ⟨t, rfl⟩ := surjective_mod A r U; rw [changeCoefficients_comm] at V
 obtain ⟨u, e⟩ := divisible_of_mod_zero A r (x := y-(A.chain ℤ).d t) (by erw [map_sub, V, sub_self]); exact ⟨u, cancel A r hr (by erw [← (A.chain ℤ).d.map_smul, e, map_sub, (A.chain ℤ).sq, sub_zero, hy])⟩

def rationalize (α : Type*) : (α →₀ℤ) →ₛₗ[Int.castRingHom ℚ] α →₀ℚ :=
    mapRange.linearMap (lin (Int.castRingHom ℚ))
lemma rationalize_single {α : Type*} (a : α) (z : ℤ) : rationalize α (single a z) = single a
    (z : ℚ) := mapRange_single (hf := (lin (Int.castRingHom ℚ)).map_zero)

-- clear denominators by product, induct
lemma clear_denominators {α : Type*} (x : α →₀ℚ) : ∃ r : ℕ, 0<r ∧ ∃ z,
    (r : ℚ) • x = rationalize α z := by
 classical
 induction x using Finsupp.induction with
 | zero => exact ⟨1, by norm_num, 0, by simp⟩
 | single_add a b x ax bz ih =>
    obtain ⟨r, hr, z, e⟩ := ih
    have K : (b.den : ℚ)*b = (b.num : ℚ) := Rat.den_mul_eq_num b
    refine ⟨r*b.den, Nat.mul_pos hr b.den_pos, (r : ℤ) • single a b.num+(b.den : ℤ) • z,?_⟩
    rw [map_add, map_smulₛₗ, map_smulₛₗ, rationalize_single,← e, Nat.cast_mul, smul_add]
    congr 1
    · simp [smul_single, mul_assoc, K]
    rw [← mul_smul]; simp [mul_comm]

lemma rationalize_injective : Injective (rationalize (A.C n)) :=
    mapRange_injective _ ((lin (Int.castRingHom ℚ)).map_zero) (Int.cast_injective (α := ℚ))

lemma integral_vanishing (h : (A.chain ℚ).Vanishes n)
    (p : ∀ r, 0<r → (A.chain (ZMod r)).Vanishes (n+1)) : (A.chain ℤ).Vanishes n := by
 intro x e; obtain ⟨y, hy⟩ := h _ (cycle_changeCoefficients A (Int.castRingHom ℚ) e); obtain ⟨r, hr, z, Z⟩ := clear_denominators y
 refine boundary_of_multiple A r hr (p _ hr) ⟨z,?_⟩; apply rationalize_injective A (n := n); change changeCoefficients A (Int.castRingHom ℚ) n _ = changeCoefficients A _ _ _; rw [map_smulₛₗ,←changeCoefficients_comm,←hy]; rw [show changeCoefficients A (Int.castRingHom ℚ) (n+1) z = (r : ℚ) • y from Z.symm]; simp
end AlgebraicTopology.FaceSystem

end

end

end OAI
