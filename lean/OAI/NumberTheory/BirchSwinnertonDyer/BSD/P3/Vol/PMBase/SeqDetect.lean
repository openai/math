module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SeqDetect

/-! # Vector detection for soft moment precision -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C} {I : Type*}

instance (A : PMBase W I) : Control.SeqDetect (no_index A.ctrl) := by
  refine Control.SeqDetect.of_test (fun k i x =>
    ∀ p, IsTest ((-(k+1:ℝ))*A.neg i) ((k+1)*A.pos i) p →
      ∀ h, 1 ≤ h →
        ocost (moment x p)
          (-(k+1:ℝ)⁻¹ * A.prec i +
            ((2 + Growth.id)^k) (|(|A.u i| + ell p.natDegree)| + h)) ≤
          ENNReal.ofReal (Real.exp (-h))) ?_ ?_
  · rintro m n a ha ⟨k, hk⟩
    exact ⟨ha, (k+1:ℝ)⁻¹, by positivity, (k+1:ℝ), by positivity,
      weight_iff.mpr ⟨_, fun t => hk _ _ _ t.p t.ok⟩⟩
  · rintro m b ⟨-, c, hc, B, hB, hw⟩
    obtain ⟨P,hP⟩ := weight_iff.mp hw
    obtain ⟨d,hd⟩ := P.power
    obtain ⟨n,hn⟩ := exists_nat_gt (max B c⁻¹)
    refine ⟨max d n, fun k hk i y p hp h hh => ?_⟩
    obtain ⟨dk,nk⟩ := max_le_iff.mp hk
    obtain ⟨lo,hi⟩ := max_le_iff.mp (hn.le.trans (show (n:ℝ) ≤ k + 1 by
      exact_mod_cast nk.trans (Nat.le_succ k)))
    have ci : (k+1:ℝ)⁻¹ ≤ c := by
      simpa using one_div_le_one_div_of_le (inv_pos.mpr hc) hi
    have hneg := A.neg_nonneg i
    have hpos := A.pos_nonneg i
    have test : IsTest (-B * A.neg i) (B * A.pos i) p :=
      fun x hx => hp x (Set.Icc_subset_Icc (by gcongr) (by gcongr) hx)
    refine (ocost_mono _ ?_).trans (hP ⟨⟨i,y,()⟩,p,test⟩ h hh)
    let t := |(|A.u i| + ell p.natDegree)| + h
    have ht : 0 ≤ t := add_nonneg (abs_nonneg _) (zero_le_one.trans hh)
    refine add_le_add
      (mul_le_mul_of_nonneg_right (neg_le_neg ci) (A.prec_nonneg i)) ?_
    change P t ≤ ((2 + Growth.id)^k) t
    simp [ht]
    exact (hd t ht).trans (pow_le_pow_right₀ (by linarith) dk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
