module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLocal
import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic

/-!
Residue valuation interface. We also give the pivot estimate used in
peeling a unit of degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

open _root_.OAI.NumberTheory.Langlands.Witt

local notation "K" => Tilt p (Cp p)
local notation "ρ" => Frame.red p K

private lemma ord_eq {x : R} {a : ℤ} (h : (ρ x).ord = (a : WithTop ℤ)) : ord x = a := by
  obtain ⟨hf, hn⟩ := Laurent.ord_eq_iff.mp h
  exact IsLeast.csInf_eq ⟨hn, fun i hi => le_of_not_gt (fun h => hi (hf i h))⟩

private lemma residue_ord {x : R} (hx : ρ x ≠ 0) : (ρ x).ord = (ord x : WithTop ℤ) := by
  obtain ⟨a, ha⟩ := Laurent.exists_ord_eq hx
  rwa [ord_eq ha]

lemma ord_of_red_zero {x : R} (h : ρ x = 0) : ord x = 0 := by simp [ord, h]

lemma ord_of_nonunit {x : R} (h : ¬ IsUnit x) : ord x = 0 :=
  ord_of_red_zero (not_not.mp fun hn => h ((Frame.isUnit_iff _).mpr hn))

open scoped Laurent.PAdic in
private lemma ord_padic_eq (x : ℚ_[p]) : ord (algebraMap _ R x) = x.valuation := by
  by_cases hx : x = 0
  · rw [hx, map_zero, ord_of_red_zero (map_zero _), Padic.valuation_zero]
  apply ord_eq
  rw [IsScalarTower.algebraMap_apply _ (Laurent p (unitBall K))]
  rw [show algebraMap (Laurent p (unitBall K)) R = Frame.of from rfl, Frame.red_of,
    Laurent.map_algebraMap]
  apply (Laurent.radius_strictAnti p).injective
  rw [← Laurent.norm_eq_radius, norm_algebraMap, norm_one, mul_one, Laurent.radius_coe,
    Padic.norm_eq_zpow_neg_valuation hx]

theorem degreeAPI (p : ℕ) [Fact p.Prime] : DegreeAPI p where
  ord_mul {x y} hx hy := ord_eq (by
    rw [map_mul, Laurent.ord_mul, residue_ord (hx.map _).ne_zero, residue_ord (hy.map _).ne_zero,
      WithTop.coe_add])
  ord_padic := ord_padic_eq
  isInt_some x := by
    let red := Frame.red p (Tilt p (Cp p))
    refine Iff.trans ?_ (Iff.trans (Frame.integral_small_iff x) ?_)
    · constructor
      · exact fun ⟨d, hd, h⟩ => ⟨_, div_pos hd (logP_pos p), h⟩
      · rintro ⟨s, hs, h⟩
        refine ⟨_, mul_pos hs (logP_pos p), ?_⟩
        rwa [IsInt, ideal, mul_div_cancel_right₀ _ (logP_pos p).ne']
    rw [← Laurent.fil_zero_iff, ← Laurent.le_ord_iff]
    change _ ≤ (red x).ord ↔ _
    by_cases hx : red x = 0
    · simp [hx, ord_of_red_zero hx]
    · rw [residue_ord hx, WithTop.coe_le_coe]

lemma p_is_unit : IsUnit (p : R) := by
  have h : IsUnit (p : ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simpa only [map_natCast] using h.map (algebraMap _ R)

attribute [local instance] degreeAPI

lemma ord_p : ord (p : R) = 1 := by
  simpa using ord_padic (p := p) (p : ℚ_[p])

lemma pivot {x : R} (hx : ord x < 0) :
    ∃ b : R, b * x * (p : R) = 1 ∧ 0 ≤ ord b ∧
      ∀ y : R, ord x ≤ ord y → 0 ≤ ord (b * y * (p : R)) := by
  have hu : IsUnit x := by
    by_contra hn
    exact hx.ne (ord_of_nonunit hn)
  obtain ⟨b, h⟩ := isUnit_iff_exists_inv'.mp (hu.mul p_is_unit)
  rw [← mul_assoc] at h
  have hb : IsUnit b := isUnit_iff_exists_inv.mpr ⟨x*p, by rwa [← mul_assoc]⟩
  have h1 : ord (1 : R) = 0 := by simpa using ord_padic (p := p) 1
  have he := congrArg ord h
  rw [ord_mul (hb.mul hu) p_is_unit, ord_mul hb hu, ord_p, h1] at he
  refine ⟨b, h, by omega, fun y hy => ?_⟩
  by_cases hy' : IsUnit y
  · rw [ord_mul (hb.mul hy') p_is_unit, ord_mul hb hy', ord_p]
    omega
  · rw [ord_of_nonunit]
    rw [(Commute.all _ _).isUnit_mul_iff, (Commute.all _ _).isUnit_mul_iff]
    exact fun hz => hy' hz.1.2

end OAI.NumberTheory.Langlands.Fr
