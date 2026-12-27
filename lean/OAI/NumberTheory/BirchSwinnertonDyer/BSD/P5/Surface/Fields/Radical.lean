module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields.Narrow

/-! Unramified quadratic extensions from units congruent to 1 modulo 4. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields

open P6.Star.Two NumberField
open scoped LocalNorm

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

/-- Class represented by a unit congruent to 1 mod 4. -/
@[expose] def Primary (ξ : Sq F) : Prop :=
  ∃ z : F, sc z = ξ ∧ LocalFld.val F z = 1 ∧ LocalFld.val F (z - 1) ≤ LocalFld.val F 4

lemma primary_of_odd (h : LocalFld.val F 2 = 1) (ξ : Sq F)
    (he : Sq.parity (LocalFld.val F) ξ = 0) : Primary ξ := by
  obtain ⟨z, hz, eq⟩ := (Sq.parity_eq_zero _ (LocalFld.val_surjective F) _).mp he
  refine ⟨z, eq, hz, ?_⟩
  rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, h, one_pow]
  exact (LocalFld.val F).map_sub_le hz.le (map_one _).le

private lemma fixed_root {z : F} (unit : LocalFld.val F z = 1)
    (four : LocalFld.val F (z - 1) ≤ LocalFld.val F 4)
    {y : AlgebraicClosure F} (hy : y ^ 2 = algebraMap F _ z)
    {σ} (hσ : σ ∈ localInertia F) : σ y = y := by
  have normY : ‖y‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg y) (by decide : (2 : ℕ) ≠ 0), ← norm_pow, hy,
      norm_algebraMap']
    exact (LocalFld.val_eq_one F).mp unit
  let T := (y - 1) / 2
  have eq : T ^ 2 + T = algebraMap F _ ((z - 1) / 4) := by
    rw [map_div₀, map_sub, map_one, map_ofNat, ← hy]
    dsimp only [T]
    ring
  have small : ‖T‖ ≤ 1 := by
    have sq : ‖T‖ ^ 2 ≤ max 1 ‖T‖ := by
      rw [← norm_pow, show T ^ 2 = (T ^ 2 + T) + (-T) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (norm_neg _).le)
      rw [eq, norm_algebraMap', norm_div]
      exact div_le_one_of_le₀ ((LocalFld.val_le_val F).mp four) (norm_nonneg _)
    by_contra! hi
    rw [max_eq_right hi.le] at sq
    nlinarith
  have both : σ y = y ∨ σ y = -y := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hy, σ.commutes]
  refine both.resolve_right (fun h => ?_)
  have neg : σ T - T = -y := by
    simp [T, h, map_ofNat]; ring
  simpa [neg, normY] using hσ T small

private lemma Primary.fixed {x : F} (hx : x ≠ 0) (h : Primary (sc x))
    {y : AlgebraicClosure F} (hy : y ^ 2 = algebraMap F _ x)
    {σ} (hσ : σ ∈ localInertia F) : σ y = y := by
  obtain ⟨z, zz, u, f⟩ := h
  have nz : z ≠ 0 := by rintro rfl; simp at u
  obtain ⟨t, ht⟩ := (sc_eq_iff nz hx).mp zz
  have nt : t ≠ 0 := by rintro rfl; simp [nz] at ht
  have hy' : (y * algebraMap F _ t) ^ 2 = algebraMap F _ z := by
    rw [mul_pow, hy, ht, map_mul, map_pow]
  have fix := fixed_root u f hy' hσ
  rw [map_mul, σ.commutes] at fix
  exact mul_right_cancel₀ ((map_ne_zero _).mpr nt) fix

variable {K : Type} [Field K]

open CFT

private lemma quadratic {x : K} (y : AlgebraicClosure K) (hy : y ^ 2 = algebraMap K _ x) :
    ∃ m : GChar K, ∀ σ, m.χ σ = 1 ↔ σ y = y := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : QZ, orderOf a = 2 :=
    ⟨Multiplicative.ofAdd ((1 / (2 : ℕ) : ℚ) : AddCircle (1 : ℚ)),
      AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (by decide : 0 < 2)⟩
  have mul : a * a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
  have ne : a ≠ 1 := by intro h; simp [h] at ha
  have neg (σ : GalAbs K) (h : σ y ≠ y) : σ y = -y :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hy, σ.commutes])).resolve_left h
  let χ : GalAbs K →* QZ := {
    toFun σ := if σ y = y then 1 else a
    map_one' := _root_.ite_eq_left rfl
    map_mul' σ τ := by
      change (if σ (τ y) = y then 1 else a) = _
      by_cases ht : τ y = y
      · rw [_root_.ite_eq_left ht, mul_one, ht]
      rw [_root_.ite_eq_right ht]
      by_cases hs : σ y = y
      · rw [_root_.ite_eq_left hs, one_mul, _root_.ite_eq_right]
        exact fun e => ht (σ.injective (e.trans hs.symm))
      rw [_root_.ite_eq_right hs, mul, neg τ ht, map_neg, neg σ hs, neg_neg, _root_.ite_eq_left rfl] }
  have iff (σ) : χ σ = 1 ↔ σ y = y := by simp [χ, ne]
  refine ⟨⟨χ, ?_⟩, iff⟩
  rw [show χ.ker = MulAction.stabilizer (GalAbs K) y from Subgroup.ext iff]
  exact stabilizer_isOpen_of_isIntegral _

lemma zero_of_primary [NumberField K] [Places K] [IsPrincipalIdealRing (𝓞 K)]
    (signs : AllSigns K) (ξ : Sq K)
    (prim : ∀ v : FPlace K, Primary (Sq.map (algebraMap K v.Completion) ξ)) : ξ = 0 := by
  obtain ⟨x, hx, rfl⟩ := ξ.exists_rep
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x)
    (by decide : 0 < 2)
  obtain ⟨m, hm⟩ := quadratic y hy
  have ur (v) : m.unr v := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine (hm (v.loc σ)).mpr (v.prolong.injective (((Place.finite v).loc_apply σ y).trans ?_))
    specialize prim v
    rw [Sq.map_sc] at prim
    exact prim.fixed ((map_ne_zero _).mpr hx) (by
      rw [← map_pow, hy, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) hσ
  have fixed (τ) := (hm τ).mp (trivial_char signs m ur τ)
  obtain ⟨t, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  rw [← map_pow] at hy
  rw [← RingHom.injective _ hy, sc_sq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields
