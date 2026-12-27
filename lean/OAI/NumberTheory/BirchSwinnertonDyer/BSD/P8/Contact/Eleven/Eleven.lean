module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Two
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# F₁ model

Integral point, good reduction and exact contact coefficient 9 at 11.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

open P6.Three89 WeierstrassCurve.Affine

namespace Eleven

abbrev V := model (-4) ℤ

lemma equation {S : Type} [CommRing S] (k : ℤ →+* S) :
    (V.map k).toAffine.Equation 13 33 := by
  rw [map_model,equation_iff]
  norm_num [model]

lemma ns {K : Type} [Field K] (k : ℤ →+* K) : (V.map k).toAffine.Nonsingular 13 33 := by
  rw [nonsingular_iff]
  refine ⟨equation k,?_⟩
  by_contra! h
  rw [map_model] at h
  norm_num [model] at h
  apply one_ne_zero (α := K)
  linear_combination -29*h.1 - 163*h.2

lemma exists_y : ∃ y : (sm V).pts ℤ, XY y 13 33 :=
  exists_xy (equation _) (fun i => by simpa [map_ofNat] using ns _)

def y := exists_y.choose

lemma xy : XY y 13 33 := exists_y.choose_spec

lemma aff : Aff y := xy.aff

def up : (sm V).bc (algebraMap ℤ ℚ) ≅ F1.toGS :=
  eqToIso (congrArg sm (map_model (-4) (algebraMap ℤ ℚ))) ≪≫ upgrade _

lemma generic : up.hom.onPts ℚ ((sm V).extend ℤ ℚ y) = R := by
  have cast {U W : WeierstrassCurve ℚ} (e : U = W) {p : (sm U).pts ℚ} (h : XY p 13 33) :
      XY ((eqToIso (congrArg sm e)).hom.onPts ℚ p) 13 33 := by subst W; exact h
  have a : XY ((sm V).extend ℤ ℚ y) 13 33 := by
    have m := xy.map (algebraMap ℤ ℚ) (show _ = algebraMap ℤ ℚ from rfl)
    rw [map_ofNat,map_ofNat] at m
    exact m
  exact (cast (map_model (-4) (algebraMap ℤ ℚ)) a).choose_spec

lemma good (q : Nat.Primes) (hq : 5 ∣ q.val - 1) : IsUnit ((V.Δ : ℤ) : ZMod q.val) := by
  have hn (n : ℕ) (hp : n.Prime) (hn : ¬ 5 ∣ n-1) : (n : ZMod q.val) ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq q.prop hp).mp ((ZMod.natCast_eq_zero_iff ..).mp e)
    exact hn (this ▸ hq)
  have : Fact q.val.Prime := ⟨q.prop⟩
  rw [Δ_model]
  rw [_root_.ite_eq_right (by decide), _root_.ite_eq_left rfl, Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Int.cast_ofNat]
  have x : (389 : ZMod q.val) ≠ 0 := by exact_mod_cast hn 389 (by norm_num) (by decide)
  have y : (2 : ZMod q.val) ≠ 0 := by exact_mod_cast hn 2 (by decide) (by decide)
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero x (pow_ne_zero 12 y))

abbrev V11 := V.map (algebraMap ℤ (ZMod 11))

instance : V11.IsElliptic := by
  constructor
  rw [WeierstrassCurve.map_Δ]
  exact good ⟨11,by decide⟩ (by decide)

def Y : (sm V11).pts (ZMod 11) := (sm V).extend ℤ _ y

lemma root : Root Y 13 where
  one := by simp [V11,V,model]
  three := by simp [V11,V,model]
  xy := by
    have h := xy.map (algebraMap ℤ (ZMod 11)) (show _ = algebraMap ℤ (ZMod 11) from rfl)
    rw [map_ofNat,map_ofNat,show (33:ZMod 11)=0 by decide] at h
    exact h

lemma prime : Fact (Nat.Prime 11) := ⟨by decide⟩
attribute [local instance] prime

lemma five_fixed : 5 • Y = Y := odd_fixed root.neg 2

lemma slope : slopeNum V11 13 = 371 := by decide

theorem ratio : ContactRatio 5 Y Y 9 := by
  have h := root.ratio 2
  rw [slope, show (371:ZMod 11)^2 = 9 by decide] at h
  exact h

end Eleven

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
