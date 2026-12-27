module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom

/-! ### The two quadratic characters -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common WeierstrassCurve

variable (d : ℤ)

open DirichletCharacter

lemma primitive {n : ℕ} [NeZero n] (χ : DirichletCharacter ℤ n)
    (m : ℕ) (d : m ∣ n)
    (dvd : ∀ r ∈ n.divisors, r ≠ n → r ∣ m)
    (x : (ZMod n)ˣ) (h : ZMod.unitsMap d x = 1) (g : χ x ≠ 1) :
    χ.IsPrimitive := by
  unfold IsPrimitive
  by_contra hn
  have t := (factorsThrough_conductor χ).mono χ
    (dvd _ (Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne _⟩) hn) d
  have e : χ.toUnitHom x = 1 := (factorsThrough_iff_ker_unitsMap d).mp t h
  exact g (congrArg Units.val e)

public lemma primitive₀ : IsPrimitive ZMod.χ₈' :=
  primitive _ 4 (by decide) (by decide) ⟨5,5,rfl,rfl⟩ (by ext; rfl) (by decide)

public lemma primitive₁ : IsPrimitive ZMod.χ₄ :=
  primitive _ 2 (by decide) (by decide) ⟨3,3,rfl,rfl⟩ (by ext; rfl) (by decide)

local notation "Ω" => AlgebraicClosure ℚ

public lemma eigen₀ :
    ∃ u : Ω, u ^ 2 = -2 ∧ ∀ g : GalAbs ℚ, g u = ZMod.χ₈'.geo g * u := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 4)
  have h8 : z ^ 8 = 1 := by rw [show 8 = 4*2 by rfl, pow_mul, hz]; norm_num
  refine ⟨z + z^3, by linear_combination (2 + z^2) * hz, fun g => ?_⟩
  rw [map_add, map_pow, cycMod_spec g h8, MulChar.geo_apply]
  have table (a : (ZMod 8)ˣ) :
      (a.val.val = 1 ∨ a.val.val = 3) ∧ ZMod.χ₈' (a⁻¹ : (ZMod 8)ˣ) = 1 ∨
      (a.val.val = 5 ∨ a.val.val = 7) ∧ ZMod.χ₈' (a⁻¹ : (ZMod 8)ˣ) = -1 := by
    revert a; decide
  rcases table (cycMod ℚ 8 g) with ⟨ha|ha,h⟩|⟨ha|ha,h⟩ <;> rw [ha,h]
  · simp
  · rw [← pow_mul, show 3*3 = 8+1 by rfl, pow_succ z 8, h8]
    simp [add_comm]
  · rw [show 5 = 4+1 by rfl, pow_succ z 4, hz]
    norm_num; ring
  · rw [← pow_mul, show 7*3 = 8*2+(4+1) by rfl, show 7 = 4+3 by rfl, pow_add,
      pow_add, pow_mul, pow_succ z 4, hz, h8]
    norm_num

public lemma eigen₁ :
    ∃ u : Ω, u ^ 2 = -4 ∧ ∀ g : GalAbs ℚ, g u = ZMod.χ₄.geo g * u := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  have h4 : z ^ 4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, hz]; norm_num
  refine ⟨2*z, by rw [mul_pow, hz]; norm_num, fun g => ?_⟩
  rw [map_mul, map_ofNat, cycMod_spec g h4, MulChar.geo_apply]
  have table (a : (ZMod 4)ˣ) :
      a.val.val = 1 ∧ ZMod.χ₄ (a⁻¹ : (ZMod 4)ˣ) = 1 ∨
      a.val.val = 3 ∧ ZMod.χ₄ (a⁻¹ : (ZMod 4)ˣ) = -1 := by
    revert a; decide
  rcases table (cycMod ℚ 4 g) with ⟨ha,h⟩|⟨ha,h⟩ <;> rw [ha,h]
  · simp
  · rw [pow_succ, hz]
    simp

lemma quadratic {n : ℕ} [NeZero n] (χ : DirichletCharacter ℤ n)
    (hd : d = -2 ∨ d = -4)
    (e : ∃ u : Ω, u^2 = d ∧ ∀ g : GalAbs ℚ, g u = χ.geo g * u) :
    E.GeometricTwist (C d) χ := by
  obtain ⟨u,hu,k⟩ := e
  have ne : u ≠ 0 := by
    intro h
    rcases hd with rfl|rfl <;> norm_num [h] at hu
  have hy : (W d).a₁ = 0 ∧ (W d).a₃ = 0 := by
    rcases hd with rfl|rfl <;> exact ⟨rfl,rfl⟩
  let c : VariableChange Ω := ⟨Units.mk0 u ne, 0, 0, u^3/2⟩
  refine EC.pointTwist_of_change χ c ?_ hy.1 hy.2 rfl rfl k ?_
  · unfold W
    rw [map_model, map_model]
    have eq : model d Ω = ⟨0,u^2,0,-2*u^4,u^6/4⟩ := by
      rw [show u^6 = (u^2)^3 by ring, show u^4 = (u^2)^2 by ring, hu]
      rcases hd with rfl|rfl <;> norm_num [model]
    rw [eq]
    ext <;> simp [model, c, variableChange_def, ne] <;> field_simp
    ring
  · intro g
    change g (u^3/2) = _ * (u^3/2)
    rw [map_div₀, map_pow, k, map_ofNat]
    rcases EC.char_sign χ g with h|h <;> rw [h] <;> push_cast <;> ring


public theorem geometricTwist₀ : E.GeometricTwist F0 ZMod.χ₈' :=
  quadratic _ _ (.inl rfl) (by simpa using eigen₀)

public theorem geometricTwist₁ : E.GeometricTwist F1 ZMod.χ₄ :=
  quadratic _ _ (.inr rfl) (by simpa using eigen₁)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
