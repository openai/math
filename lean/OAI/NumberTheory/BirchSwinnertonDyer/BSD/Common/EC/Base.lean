module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Split.Split


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6.Three89.Split Complex Filter Topology
open BSDSpec.Taylor

variable (E : EC ℚ)

/-- With completion folded in; the entire function H stores the data. -/
def page : Page where
  N := E.conductor
  ε := E.rootNumber
  r := E.analyticRank
  H z := if z = 0 then E.leadingCoeff else G E z / z^E.analyticRank

theorem page_N : E.page.N = E.conductor := rfl
theorem page_ε : E.page.ε = E.rootNumber := rfl
theorem page_r : E.page.r = E.analyticRank := rfl
theorem page_A : E.page.A = A E := rfl

theorem page_H_zero : E.page.H 0 = E.leadingCoeff := by simp [page]
theorem page_H_ne : E.page.H 0 ≠ 0 := by
  rw [page_H_zero]; exact E.leadingCoeff_ne

theorem page_H_entire (z : ℂ) :
    AnalyticAt ℂ E.page.H z := by
  by_cases hz : z = 0
  case neg =>
    refine (((diff_G E).analyticAt _).fun_div (analyticAt_id.fun_pow E.analyticRank)
      (pow_ne_zero _ hz)).congr ?_
    filter_upwards [eventually_ne_nhds hz] with y hy
    simp [page, hy]
  subst z
  obtain ⟨g,hg,-,he⟩ := (E.entireL_differentiable.analyticAt _).analyticOrderAt_eq_natCast.mp
    E.analyticOrderAt_one
  have hd : AnalyticAt ℂ (fun z => g (1+z)) 0 :=
    AnalyticAt.comp (by simpa using hg) (analyticAt_const.fun_add analyticAt_id)
  have he' : (fun z => E.entireL (1+z)) =ᶠ[𝓝 0] fun z => z^E.analyticRank * g (1+z) := by
    have ht : Tendsto (fun z : ℂ => 1+z) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1:ℂ)) |>.add (tendsto_id (α:=ℂ) (x:=𝓝 0))
    filter_upwards [ht.eventually he] with z hz
    simpa using hz
  have hc : g (1+0) = E.leadingCoeff := by
    rw [← HasLead.iteratedDeriv_lead hd he', iteratedDeriv_comp_const_add]
    simp [EC.leadingCoeff]
  refine ((factor_analytic E).fun_mul hd).congr ?_
  filter_upwards [he', G_eventually E] with z hz hez
  by_cases h : z = 0
  · subst z
    rw [page_H_zero, factor_zero, one_mul, hc]
  · simp only [page, _root_.ite_eq_right h, hez, hz]
    field_simp

theorem page_G : E.page.G = G E := by
  let f := E.page.G
  have eq (z : ℂ) (hz : z ≠ 0) : f z = G E z := by
    simp only [f, Page.G, page, _root_.ite_eq_right hz]
    field_simp
  funext z
  rcases eq_or_ne z 0 with rfl|hne
  · have h : AnalyticAt ℂ f 0 :=
      (analyticAt_id.fun_pow _).fun_mul (E.page_H_entire _)
    refine tendsto_nhds_unique
      (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (((diff_G E).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun z hz => (eq z hz).symm
  exact eq z hne

theorem page_reflection (z : ℂ) : E.page.G (-z) = E.page.ε * E.page.G z := by
  rw [page_G]
  exact G_flip E z

theorem page_xi (z : ℂ) :
    E.page.G z = (Real.sqrt E.conductor : ℂ)^z * (2*Real.pi) * E.xi (1+z) := by
  change _ = (root E : ℂ)^z * _ * _
  have hn : (root E : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rp E).ne'
  rw [page_G, G_xi, cpow_add _ _ hn, cpow_one, A]
  push_cast
  field_simp

private theorem page_symmetry (z : ℂ) :
    (-1)^E.page.r * E.page.H (-z) = E.page.ε * E.page.H z := by
  have eq {x : ℂ} (hx : x ≠ 0) :
      (-1)^E.page.r * E.page.H (-x) = E.page.ε * E.page.H x := by
    have := E.page_reflection x
    rw [Page.G, Page.G, neg_pow] at this
    apply mul_left_cancel₀ (pow_ne_zero E.page.r hx)
    linear_combination this
  rcases eq_or_ne z 0 with rfl|hne
  · have L : Continuous (fun z : ℂ => (-1)^E.page.r * E.page.H (-z)) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun z =>
        (E.page_H_entire _).continuousAt.comp (f := (-·)) (continuousAt_id.neg))
    have R : Continuous (fun z : ℂ => E.page.ε * E.page.H z) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun z => (E.page_H_entire _).continuousAt)
    exact tendsto_nhds_unique
      (L.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ)))
      ((R.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun z hz => (eq hz).symm))
  exact eq hne

theorem page_rootNumber : E.page.ε = (-1)^E.page.r := by
  have := E.page_symmetry 0
  rw [neg_zero] at this
  exact_mod_cast mul_right_cancel₀ E.page_H_ne this.symm

theorem page_even (z : ℂ) : E.page.H (-z) = E.page.H z := by
  have := E.page_symmetry z
  rw [page_rootNumber] at this
  push_cast at this
  exact mul_left_cancel₀ (by simp) this

theorem page_L : E.page.L = E.entireL := by
  funext s
  obtain ⟨z, rfl⟩ := show ∃ z, s = 1 + z from ⟨s-1,by ring⟩
  have ea : Real.sqrt E.conductor = A E * (2 * Real.pi) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  have ha : (A E : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Apos E).ne'
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Page.L, Page.u, add_sub_cancel_left, mul_left_comm, ← Page.G, page_xi, page_A,
    E.entireL_eq_xi, ea, ofReal_mul, mul_cpow_ofReal_nonneg (Apos E).le (by positivity),
    cpow_add _ _ hp, cpow_neg, cpow_one, ofReal_mul, ofReal_ofNat]
  have hn : (A E : ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl ha)
  field_simp

theorem page_u_zero : E.page.u 0 = E.leadingCoeff := by
  simp [Page.u, page_H_zero]

theorem page_B : E.page.B = E.leadingCoeff.re := by rw [Page.B,page_u_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
