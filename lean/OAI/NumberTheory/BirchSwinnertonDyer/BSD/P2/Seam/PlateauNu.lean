module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Other-end plateau masses
-/

open MeasureTheory Set

namespace Seam

variable (a b c d : ℝ)

private lemma plateau_integrable_exp :
    Integrable (fun x => Real.exp x * trPlateau a b c d x) :=
  (Real.continuous_exp.mul (trPlateau.continuous ..)).integrable_of_hasCompactSupport
    trPlateau.hasCompactSupport.mul_left

lemma plateau_nu : (plateau a b c d).nu = ∫ t, Real.exp t * trPlateau a b c d t := by
  rw [← Profile.integral_comp_of_mp (α := TimeAxis) TimeType.measurePreserving_t
    (plateau_integrable_exp a b c d).aestronglyMeasurable]
  simp [Profile.nu, TimeType.R]

variable {a b c d}

private lemma iexp (h : a ≤ b) :
    ∫ x in Icc a b, Real.exp x = Real.exp b - Real.exp a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
    (Real.continuous_exp.intervalIntegrable ..)

lemma plateau_nu_le (had : a ≤ d) (b c : ℝ) :
    (plateau a b c d).nu ≤ Real.exp d - Real.exp a := by
  rw [plateau_nu, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a d),
    ← iexp had]
  · exact setIntegral_mono_on (plateau_integrable_exp ..).integrableOn
      Real.continuous_exp.integrableOn_Icc measurableSet_Icc
      (fun _ _ => mul_le_of_le_one_right (Real.exp_pos _).le (trPlateau.le_one ..))
  · intro x hx
    rw [trPlateau.zero (fun h => hx (Ioo_subset_Icc_self h)), mul_zero]

lemma le_plateau_nu (hab : a < b) (hcd : c < d) :
    Real.exp c - Real.exp b ≤ (plateau a b c d).nu := by
  obtain h | h := le_total b c
  · rw [← iexp h, plateau_nu]
    refine le_trans ?_ (setIntegral_le_integral (s := Icc b c) (plateau_integrable_exp ..)
      (.of_forall (fun _ => mul_nonneg (Real.exp_pos _).le (trPlateau.nonneg ..))))
    exact le_of_eq (setIntegral_congr_fun measurableSet_Icc
      (fun x hx => by rw [trPlateau.one hab hcd hx, mul_one]))
  · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr h)).trans
      (Profile.nu_nonneg (plateau_nonneg a b c d))

lemma nu_color {F : Level} {p : Seam} (hp : p.AtLevel F) (g : F.G) :
    (p.color F g).nu = (∫ t, Real.exp t * p.down F ⟨t,g⟩) / F.degree := by
  classical
  let q := p.color F g
  have hq : q.AtLevel F := color_atLevel hp le_rfl
  have he (s : F.Time) :
      q.down F s = if s.g = g then p.down F s else 0 := by
    have := congrArg TimeType.g (F.resTime_liftTime s)
    change F.res _ = s.g at this
    simp [Profile.down, q, this]
  let := Fintype.ofFinite F.G
  rw [hq.nu_eq, TimeType.integral_eq_sum (q.integrable_R_down F), smul_eq_mul,
    ← Nat.card_eq_fintype_card, Level.card_G]
  rw [Finset.sum_eq_single g]
  · simp [he, TimeType.R, div_eq_inv_mul]
  · intro x _ hx
    simp [he,hx]
  · simp

lemma colPlateau_nu (F : Level) (g : F.G) (a b c d : ℝ) :
    (colPlateau F g a b c d).nu = (plateau a b c d).nu / F.degree := by
  rw [colPlateau, nu_color (plateau_atLevel ..), plateau_nu]
  simp [Profile.down]

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
