module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spec


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
open H SharedCat FreqBox Real

variable {A : Arith} [Shifts A] (T : Tape A) [T.Good]
variable {B : FreqBox} {w v : ℝ}

theorem deg_face_le (t : Tint) (hw : B.μ ≤ w) :
    deg (face (T.cut w (B.pole t))) ≤ B.bound t T.rates w := by
  rw [deg_face]; exact T.cost_bound B t hw

variable (q : Nat.Primes) (t : Tint)

/-- Independence of the two half packets means colength on their
intersection (even both widened by any U) charges both losses. -/
private lemma halves (act : B.Active q v) (D : ℝ) :
    let d := A.shiftP q D
    ∀ U : CategoryTheory.Subobject (d.red (T.obj v)),
      colen (d.spec (T.cut v (B.halfL.pole t)) ⊔ U) +
        colen (d.spec (T.cut v (B.halfR.pole t)) ⊔ U) ≤
      colen (d.spec (T.cut v (B.pole t)) ⊔ U) := by
  intro d U
  rw [T.spec_half act (le_refl d) t, ← colen_inf]
  · exact colen_anti (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  · exact top_unique ((T.spec_half_span act (le_refl d) t).symm.trans_le
      (sup_le_sup le_sup_left le_sup_left))

theorem colen_spec_digit_ge {s : ℝ} (act : B.Active q s) (hs : s ≤ v)
    {D : ℝ} (hD : exp B.y * (s-B.h * logPeriod q) ≤ D) :
    let d := A.shiftP q D
    B.ν * ((s-B.h * logPeriod q) / t.deg) ≤
      colen (d.spec (T.cut v (B.pole t)) ⊔ d.spec (T.cut v (s • Pole.atBase (.finite q)))) := by
  intro d
  have h : 0 ≤ s - B.h * logPeriod q := sub_nonneg.mpr act
  apply B.bisect_ν (div_nonneg h t.cast_deg_pos.le)
    (fun C => colen (d.spec (T.cut v (C.pole t)) ⊔ d.spec (T.cut v (s • Pole.atBase (.finite q)))))

  · intro C hc eq
    have hc' : C.x ≤ B.y := C.xy.le.trans (band_subset.mp hc.1).2
    have hdur : C.digitDur q s ≤ D := by
      rw [digitDur, eq]
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc') h).trans hD
    refine le_trans ?_ (Depth.colen_sup_spec_mono ((A.shiftP q).monotone hdur) _ _)
    rw [sup_eq_left.mpr (T.spec_digit_whole q C t hs le_rfl),
      T.colen_spec_box _ _ _ (((act.of_le hc.2).mono hs).μ_lt.le)]
    rw [Shift.cost_apply, Arith.shiftP, A.weight_shiftBase, one_mul, digitDur, eq]
    · exact le_of_eq (by ring)
    · rw [digitDur, eq]
      exact mul_nonneg (exp_pos _).le h
  · intro C hc _
    exact T.halves q t ((act.of_le hc.2).mono hs) D _

theorem defect_radial_ge (hw : B.μ ≤ w) (h : w ≤ v) :
    B.bound t T.rates v - B.bound t T.rates (w + B.h * logPeriod q) ≤
      (A.shiftP q (exp B.y * (v-w-B.h * logPeriod q))).defect (T.radial q w v (B.pole t)) := by
  refine le_trans (b := B.ν * ((v-w-B.h * logPeriod q) / t.deg)) ?_ ?_
  · unfold bound; exact le_of_eq (by ring)
  rcases le_total (B.h * logPeriod q) (v-w) with act|h'
  · rw [T.defect_radial_eq q _ h (pole_nonneg _ _) ((B.width_pole_le_μ t).trans hw)]
    exact T.colen_spec_digit_ge q t act (sub_le_self _ (B.μ_pos.le.trans hw)) le_rfl
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos B.ν_pos.le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') t.cast_deg_pos.le))
      (Depth.defect_nonneg _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
