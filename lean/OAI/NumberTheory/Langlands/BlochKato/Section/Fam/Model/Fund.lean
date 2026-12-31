module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Centering
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.FundCore

/-!
# Spectral reserve

Given the affine-intercept laws, completing the square delivers a
reserve satisfying both subdivision and RR. No exact choice of the
optimizing twist is needed.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable (h : F.Affine) (hdense : DenseRange B.score.vec)
variable {M : F.Model} (hm : M.Admissible) {x y : F.Generic} (hc : F.Cell x y)

include h hm hc

lemma twist_eq_fund {d} (hd : B.D.deg d = 0) :
    ((twist d M).chiOn x y).toReal = M.fund x y -
      ‖(M.spectral y - M.spectral x) + (rk y - rk x) • B.cls d‖^2 / (rk y - rk x) / 2 := by
  rw [fund, h.formula hm hc, polar, Surface.form, hd]
  rcases hc.le.eq_or_lt with rfl | hxy
  · simp
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  simp only [Pi.zero_apply]
  have := sub_pos.mpr (rk_strictMono hxy)
  field_simp
  ring

theorem twist_le_fund {d} (hd : B.D.deg d = 0) :
    ((twist d M).chiOn x y).toReal ≤ M.fund x y := by
  rw [twist_eq_fund h hm hc hd, sub_le_self_iff]
  have := sub_nonneg.mpr (rk_mono hc.le)
  positivity

include hdense

theorem fund_induction {P : ℝ → Prop}
    (hp : IsClosed {x | P x})
    (hstep : ∀ d, B.D.deg d = 0 → P (((twist d M).chiOn x y).toReal)) :
    P (M.fund x y) := by
  have all (v : B.score.Space) :
      P (M.fund x y - ‖(M.spectral y - M.spectral x) + (rk y - rk x) • v‖ ^ 2 /
        (rk y - rk x) / 2) := by
    induction v using (B.denseRange_center hdense).induction_on with
    | hp =>
      change IsClosed ((fun v => _) ⁻¹' {x | P x})
      exact hp.preimage (by fun_prop)
    | ih d =>
      simpa only [twist_eq_fund h hm hc d.property] using hstep d.val d.property
  by_cases he : rk y - rk x = 0
  · simpa [he] using all 0
  simpa [smul_smul, he] using all (-((rk y - rk x)⁻¹ • (M.spectral y - M.spectral x)))

theorem fund_le {u} (hu : ∀ d, B.D.deg d = 0 → ((twist d M).chiOn x y).toReal ≤ u) :
    M.fund x y ≤ u :=
  fund_induction h hdense hm hc isClosed_Iic hu

omit hc in
/-- Spectral reserve meets both laws. -/
theorem reserve_fund [F.Sound] [AxisAPI] [RRAPI] : M.Reserve M.fund where
  split hc hc' := fund_le h hdense hm (hc.trans hc') fun d hd =>
    ((reserve_chi (h.twist hm d).finite).split hc hc').trans <|
      add_le_add (twist_le_fund h hm hc hd) (twist_le_fund h hm hc' hd)
  center {x y} hc {a b} ha hb s := by
    refine fund_induction h hdense hm hc (P := fun u =>
      4 * (a : ℝ) * (b : ℝ) * u + _ - _ ≤ _) ?_ ?_
    · exact isClosed_le (by fun_prop) continuous_const
    · exact fun d hd => center_twist hd (h.twist hm d).finite hc ha hb s

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
