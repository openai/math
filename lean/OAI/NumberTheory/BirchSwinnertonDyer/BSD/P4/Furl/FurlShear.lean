module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Upper

/-! # Triangularization over simple phase rings -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
open P2 P3 Patch Common.Hodge _root_.MeasureTheory MeasureTheory

variable {p : Nat.Primes}

private lemma shear_point (a b : WLoc p 1) :
    ∃ x y, b + WLoc.ι y * (a + WLoc.ι x * b) = 0 := by
  let red := WLoc.red p 1
  have div (u v : WLoc p 1) (h : ‖red v‖ ≤ ‖red u‖) :
      ∃ d, WLoc.ι d * u = v := by
    let w : TiltInt p := ⟨red v / red u, by
      change ‖red v / red u‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)⟩
    refine ⟨WInt.teich p 1 w, (WLoc.redEquiv p).injective ?_⟩
    simp only [WLoc.redEquiv_apply, map_mul, WLoc.red_ι, WInt.red_teich]
    change red v / red u * red u = red v
    by_cases hu : red u = 0
    · rw [hu] at h ⊢
      symm
      simpa using h
    · exact div_mul_cancel₀ _ hu
  rcases le_total ‖red b‖ ‖red a‖ with h|h
  · obtain ⟨d,e⟩ := div a b h
    exact ⟨0,-d, by rw [map_zero, zero_mul, add_zero, map_neg, neg_mul, e, add_neg_cancel]⟩
  · obtain ⟨d,e⟩ := div b a h
    exact ⟨1-d,-1, by rw [map_neg, map_sub, map_one, sub_mul, e]; ring⟩

private lemma shear_phase (a b : K p) :
    ∃ x y, b + (phasePeriod p 1).incl y * (a + (phasePeriod p 1).incl x * b) = 0 := by
  choose u v h using (shear_point (p := p))
  refine ⟨(a.pair b).map (Function.uncurry u), (a.pair b).map (Function.uncurry v), ?_⟩
  exact SimpleFunc.ext fun q => h (a q) (b q)

lemma shear_laurent {I : Type*} [LinearOrder I] [Fintype I] [DecidableEq I]
    (A : Matrix I I (K p)) :
    ∃ H : (Matrix I I (phasePeriod p 1).A)ˣ, H.val.det = 1 ∧
      (A * H.val.map (phasePeriod p 1).incl).BlockTriangular id := by
  obtain ⟨H,det,e⟩ := shear_upper _ shear_phase A
  obtain ⟨h,rfl⟩ := (Matrix.isUnit_iff_isUnit_det H).mpr (det.symm ▸ isUnit_one)
  exact ⟨h, det, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
