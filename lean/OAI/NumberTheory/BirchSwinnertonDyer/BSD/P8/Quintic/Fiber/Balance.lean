module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Ceiling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.LeadingEC

/-!
# Order via the relative comparison

Combine point group, analytic and local calculations via
the relative comparison.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CategoryTheory

variable [NumberField H] [Places H] (E : EC ℚ) (x : E.pts ℚ)

omit [NumberField H] [Places H] in
private lemma positive (hx : IsMWBasis (fun _ : Fin 1 => x)) :
    0 < E.pairing x x := by
  have h := E.regulator_pos
  rw [E.regulator_eq_det hx, Matrix.det_fin_one] at h
  exact h

private lemma regulator
    (hx : IsMWBasis (fun _ : Fin 1 => x)) (hc : Calm E) :
    (cabin E).torsCount = 1 ∧ (cabin E).dual.torsCount = 1 ∧
      (cabin E).regulator = 5 * E.pairing x x := by
  obtain ⟨f,_,_,hf⟩ := E.canonical_polar.2
  let u : E.pts ℚ ≃+ (cabin E).pts H :=
    AddEquiv.ofBijective (E.extend ℚ H) hc.stable
  let v : (cabin E).pts H ≃+ (cabin E).dual.pts H :=
    (GS.isoPt (asIso f) (algebraMap ℚ H)).trans
      (GS.isoPt (E.dualBC (algebraMap ℚ H)) (algebraMap H H))

  have ht : (cabin E).torsCount = 1 := by
    have : IsAddTorsionFree ((cabin E).pts H) := hc.free
    rw [AV.torsCount, Submodule.isTorsionFree_iff_torsion_eq_bot.mp (by infer_instance)]
    simp
  refine ⟨ht, ((cabin E).torsCount_congr _ v).symm.trans ht, ?_⟩

  rw [(cabin E).regulator_eq (hx.map u) ((hx.map u).map v), Matrix.det_fin_one]
  rw [← abs_of_pos (show 0 < 5 * E.pairing x x from mul_pos (by norm_num) (positive E x hx))]
  refine congrArg abs ?_
  rw [hf]
  calc
    _ = E.height (algebraMap ℚ H) (E.extend ℚ H x) (f.onPts H (E.extend ℚ H x)) :=
      E.height_bc (algebraMap ℚ H) (algebraMap H H) _ _
    _ = E.height (algebraMap ℚ H) (E.extend ℚ H x) (E.dual.extend ℚ H (f.app _ x)) := by
      rw [GS.extend, f.onPts_mapPts]
    _ = _ := by
      rw [AV.height_extend, finrank_H, nsmul_eq_mul]; norm_num

public theorem balance
    (hx : IsMWBasis (fun _ : Fin 1 => x)) (hc : Calm E)
    (hw : (cabin E).period = E.period ^ 5 / 121)
    (htam : ∀ v, (cabin E).tamagawa v = 1)
    (hL : HasLead (cabin E).euler.L 1
      (80 * (E.period : ℂ)^5 * E.pairing x x / 121)) :
    Ceiling E (E.pairing x x) := by
  let A := cabin E
  obtain ⟨hr,hB⟩ := (P7.leading_ec E H).unique hL
  obtain ⟨ht,hd,hreg⟩ := regulator E x hx hc

  change (A.B : ℂ) = _ at hB
  have he : A.B = A.period * (5 * E.pairing x x) * 16 := by
    apply Complex.ofReal_injective
    rw [hB, hw]
    push_cast
    ring
  have t : (∏ᶠ v, A.tamagawa v) = 1 := by
    simp [A, htam]
  rw [AV.B, ht, hd, Nat.cast_one, mul_one, div_one, hreg, t, Nat.cast_one, mul_one] at he
  have hh : 0 < 5 * E.pairing x x := mul_pos (by norm_num) (positive E x hx)
  have hn : Nat.card A.Sha = 16 := by
    exact_mod_cast mul_left_cancel₀ (mul_pos A.period_pos hh).ne' he
  exact ⟨hc, Nat.finite_of_card_ne_zero (by rw [hn]; decide), hn, by exact_mod_cast hr,
    ht, hd, hreg, hL, hw, htam⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
