module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# A reduction test at 23

No calculation of height is needed for the obstruction in the
quintic fiber: P is not divisible by five, by reduction.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common P6.Three89

namespace Reduce
open Cubic

local notation "V" => model (-4)

variable {A B : Type} [CommRing A] [CommRing B]

lemma eqn (A : Type) [CommRing A] : (V A).toAffine.Equation 13 33 := by
  norm_num [WeierstrassCurve.Affine.equation_iff, model]

def here (A : Type) [CommRing A] : Point (V A) :=
  .affine _ _ (eqn A)

variable [(model (-4) A).IsElliptic] [(model (-4) B).IsElliptic]

def travel (f : A →+* B) : Point (V A) →+ Point (V B) where
  toFun x := x.map f (map_model _ _)
  map_zero' := Point.map_zero ..
  map_add' _ _ := Point.map_add ..

lemma travel_here (f : A →+* B) : travel f (here A) = here B := by
  rw [here,here,travel,AddMonoidHom.coe_mk,ZeroHom.coe_mk, Point.map_affine,
    Point.affine_eq_affine]
  exact ⟨map_ofNat _ _,map_ofNat _ _⟩

lemma bijective [IsDomain A] [ValuationRing A] {K : Type} [Field K]
    [Algebra A K] [IsFractionRing A K] [CharZero K] :
    Function.Bijective (travel (algebraMap A K)) := by
  suffices ∀ (U : WeierstrassCurve K) (h : (V A).map (algebraMap A K) = U),
      Function.Bijective (fun p => p.map (algebraMap A K) h : Point (V A) → _) from
    this _ (map_model ..)
  rintro _ rfl
  exact (space (V A)).map_bijective_valuation (a := RingHom.id A) (b := algebraMap A K) rfl

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

local instance : (V (ZMod 23)).IsElliptic := by
  constructor
  rw [Δ_model]
  decide

local instance : (V ℤ_[23]).IsElliptic := by
  constructor
  apply IsUnit.of_map PadicInt.toZMod
  rw [← WeierstrassCurve.map_Δ,map_model]
  exact WeierstrassCurve.isUnit_Δ _

local notation "k" => ZMod 23

def aff : (V k).toAffine.Point ≃+ Point (V k) where
  toEquiv := Equiv.ofBijective Point.interp Point.interp_bijective
  map_add' := law.interp_add _

lemma witness : (4 : ℤ) • here k ≠ 0 := by
  let a : (V k).toAffine.Point := .mk (eqn k)
  have hn : a + a + (a + a) ≠ 0 := by
    unfold a WeierstrassCurve.Affine.Point.mk
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by decide),
        WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by
          have s : (V k).toAffine.slope 13 13 33 33 = -1 := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by decide),div_eq_iff (by decide)]
            decide
          rw [s]; decide)]
    nofun
  have : aff (a + a + (a + a)) ≠ aff 0 := aff.injective.ne hn
  rw [map_add,map_add,map_zero,show aff a = here k from rfl] at this
  change ((1:ℤ)+1+(1+1)) • _ ≠ _
  rwa [add_smul,add_smul,one_smul]

lemma witness_mod (x : Point (V k)) (n : ℤ)
    (h : (5 : ℤ) • x = n • here k) : 5 ∣ n := by
  have c : Nat.card (V k).toAffine.Point = 20 := size23
  have annihilate (y : Point (V k)) : (20 : ℤ) • y = 0 := by
    have a := card_nsmul_eq_zero' (x := y)
    rw [← Nat.card_congr aff.toEquiv, c, ← natCast_zsmul] at a
    exact a
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have period : addOrderOf ((4:ℤ) • here k) = 5 := by
    refine addOrderOf_eq_prime ?_ witness
    rw [← natCast_zsmul, ← mul_smul]
    exact annihilate _
  have : n • (4:ℤ) • here k = 0 := by
    rw [smul_comm n,←h,←mul_smul]
    exact annihilate x
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero,period] at this
  exact this

public lemma detects (p : F1.pts ℚ) (n : ℤ)
    (hp : (5:ℤ) • p = n • R) : 5 ∣ n := by
  let q : Point (V ℚ) := p
  have h : (5:ℤ) • q = n • here ℚ := hp
  let g := algebraMap ℚ ℚ_[23]
  obtain ⟨x,hx⟩ := (bijective (A := ℤ_[23])).2 (travel g q)
  have hx5 : (5:ℤ) • x = n • here ℤ_[23] := by
    apply (bijective (K := ℚ_[23])).1
    rw [map_zsmul,map_zsmul,travel_here,hx,←map_zsmul]
    rw [h,map_zsmul,travel_here]
  apply witness_mod (travel PadicInt.toZMod x)
  rw [←map_zsmul,hx5,map_zsmul,travel_here]

end Reduce
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
