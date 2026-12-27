module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Hadamard


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6.Three89.Split Complex Filter Topology Set MeasureTheory
open scoped Real ComplexOrder
open BSDSpec.Taylor Page

variable (E : EC ℚ)
/-! Growth. -/

private theorem quadratic {ε a : ℝ} (he : 0 < ε) (ha : 0 < a) :
    ∃ C : ℝ, ∀ u, 1 ≤ u → ∀ R : ℝ, Real.log u * R ≤ a * u + ε * R^2 + C := by
  let t := √(ε*a/2)
  have ht : 0 < t := by unfold t; positivity
  have het : t^2 = ε*a/2 := Real.sq_sqrt (by positivity)
  refine ⟨(8 * Real.log t ^ 2) / (4*ε), fun u hu R => ?_⟩
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t * √u by positivity)
  rw [Real.log_mul ht.ne' (by positivity), Real.log_sqrt hp.le] at hlog
  have h : Real.log u ^ 2 ≤ 4*ε*a*u + 8 * Real.log t ^ 2 :=
    calc
      _ ≤ (2*t*√u - 2 * Real.log t)^2 := by
        gcongr
        · exact Real.log_nonneg hu
        linarith
      _ ≤ 8*t^2*(√u)^2 + 8 * Real.log t ^ 2 := by
        linear_combination 4 * sq_nonneg (t*√u + Real.log t)
      _ = _ := by rw [het, Real.sq_sqrt hp.le]; ring
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination h + sq_nonneg (Real.log u - 2*ε*R)

private theorem growth_J {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℂ, ‖J E z‖ ≤ C * Real.exp (ε * ‖z‖^2) := by
  let a := (A E)⁻¹ / 2
  have ha : 0 < a := half_pos (inv_pos.mpr (Apos E))
  obtain ⟨C,hC⟩ := quadratic he ha
  obtain ⟨B,hB⟩ := decay_f E
  let g (u : ℝ) := Real.exp (-a * u)
  have hg : IntegrableOn g (Ioi 1) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
  refine ⟨(|B| * Real.exp C) * ∫ u in Ioi 1, g u, fun z => ?_⟩
  rw [← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hg.const_mul _).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  have hp := zero_lt_one.trans hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
  calc
    _ ≤ u ^ ‖z‖ * (|B| * q E u) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu.le (re_le_norm _))
        ((hB _ hu.le).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (qpos E u).le))
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm, q_eq, Real.rpow_def_of_pos hp, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simp only [g, ← Real.exp_add, Real.exp_le_exp]
      unfold a at *
      linarith [hC u hu.le ‖z‖]

open P1.MFunc

private theorem growth : Subquadratic (G E) := by
  intro ε he
  obtain ⟨C,hC⟩ := growth_J E (half_pos he)
  have ht : Tendsto (fun R : ℝ => Real.exp (ε/2 * R^2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop (by decide)).const_mul_atTop (half_pos he))
  filter_upwards [ht.eventually (eventually_ge_atTop ((C+C) / A E))]
    with R hR z hz
  subst R
  have hn : ‖(E.rootNumber : ℂ)‖ = 1 := by rcases E.rootNumber_eq with h|h <;> simp [h]
  rw [G_split, norm_div, norm_real, Real.norm_of_nonneg (Apos E).le]
  calc
    _ ≤ (C * Real.exp (ε/2 * ‖z‖^2) + C * Real.exp (ε/2 * ‖z‖^2)) / A E := by
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (Apos E).le
      rw [norm_mul, hn, one_mul]
      exact add_le_add (hC z) (by simpa using hC (-z))
    _ ≤ Real.exp (ε/2 * ‖z‖^2) * Real.exp (ε/2 * ‖z‖^2) := by
      rw [← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable [HalfPlane]

public theorem page_G_right {z : ℂ} (hz : 0 < z.re) : E.page.G z ≠ 0 := by
  have he : 1 < (1+z).re := by simpa
  have hp := zero_lt_one.trans he
  rw [page_G, G_eq E hp, factor]
  exact mul_ne_zero (mul_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (Apos E).ne')))
    (Gamma_ne_zero_of_re_pos hp)) (HalfPlane.nonzero E he)

public theorem page_line {z : ℂ} (hz : E.page.G z = 0) : z.re = 0 := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact E.page_G_right (z:=-z) (by simpa) (by rw [page_reflection, hz, mul_zero])
  exact E.page_G_right h hz

private def mf : P1.MFunc := .ofEntire E.page.H E.page_H_entire ⟨0,E.page_H_ne⟩

omit [HalfPlane] in
private theorem mf_zero (z : ℂ) :
    E.mf.ord z = 0 ↔ E.page.H z ≠ 0 :=
  ord_zero

private theorem mf_support {z : ℂ} (h : E.mf.ord z ≠ 0) :
    z.re = 0 ∧ z.im ≠ 0 := by
  rw [Ne, mf_zero, not_ne_iff] at h
  have he := E.page_line (z:=z) (by rw [Page.G,h,mul_zero])
  refine ⟨he, fun him => ?_⟩
  obtain rfl : z = 0 := Complex.ext he him
  exact E.page_H_ne h

private theorem mf_had : E.mf.Had := by
  refine .of_subquadratic (fun z => ord_nonneg.mpr (E.page_H_entire z))
    ((E.mf_zero _).mpr E.page_H_ne)
    (fun z hz => by simp [(E.mf_support hz).1]) ?_
  intro ε he
  filter_upwards [growth E ε he, eventually_ge_atTop 1] with R hG hR z hz
  subst R
  refine le_trans ?_ (hG z rfl)
  rw [← page_G, Page.G, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hR)

omit [HalfPlane] in
private theorem mf_neg (z : ℂ) :
    E.mf.ord (-z) = E.mf.ord z := by
  have : E.page.H ∘ (fun z => -z) = E.page.H := funext E.page_even
  rw [← WithTop.coe_inj, ← order_eq, ← order_eq]
  simpa only [this] using! (meromorphicOrderAt_comp_of_deriv_ne_zero
    (x := z) (f := E.page.H) (g := (fun z => -z)) (analyticAt_id.neg) (by simp)).symm

omit [HalfPlane] in
public theorem page_G_entire (z : ℂ) :
    AnalyticAt ℂ E.page.G z := by
  rw [page_G]
  exact (diff_G E).analyticAt z

public theorem page_multiplicity (t : ℝ) :
    analyticOrderAt E.page.G (I*t) = E.page.m t := by
  apply (_root_.ENat.natCast_toNat _).symm
  intro h
  refine (E.page_G_right (z:=1) (by simp))
    (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => E.page_G_entire z) analyticOnNhd_const
      isPreconnected_univ (mem_univ _) (analyticOrderAt_eq_top.mp h) (mem_univ _))

public theorem page_m_ne (t : ℝ) :
    E.page.m t ≠ 0 ↔ E.page.G (I*t) = 0 := by
  simpa only [page_multiplicity, Nat.cast_eq_zero, not_ne_iff] using
    (E.page_G_entire (I*t)).analyticOrderAt_eq_zero.not

private def upper (t : Half) : ℂ := I * (t:ℝ)

omit [HalfPlane] in
private theorem inj : Function.Injective upper := by
  intro t u e
  unfold upper at e
  exact Subtype.ext (ofReal_injective (mul_left_cancel₀ I_ne_zero e))

private theorem mf_ord (t : Half) : E.mf.ord (upper t) = E.page.m t := by
  have ht : 0 < (t:ℝ) := t.property
  have hm := E.page_multiplicity t
  have hp : AnalyticAt ℂ (fun z => z ^ E.page.r) (upper t) := analyticAt_id.fun_pow _
  change analyticOrderAt ((fun z => z ^ E.page.r)*E.page.H) (upper t) = _ at hm
  rw [analyticOrderAt_mul hp (E.page_H_entire _),
    hp.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (by simp [upper,ht.ne'])), zero_add] at hm
  rw [← WithTop.coe_inj, ← order_eq]
  change meromorphicOrderAt E.page.H _ = _
  rw [(E.page_H_entire _).meromorphicOrderAt_eq, hm]
  simp

public theorem page_summable : Summable fun t : Half => E.page.m t / (t:ℝ)^2 := by
  have hs : Summable fun t : Half => E.page.m t / (1+(t:ℝ))^2 := by
    refine (E.mf_had.summable.comp_injective inj).congr fun t => ?_
    have ht : 0 < (t:ℝ) := t.property
    rw [Function.comp_apply, mf_ord]
    simp [upper, abs_of_pos ht]
  refine (hs.mul_left 4).of_norm_bounded_eventually ?_
  filter_upwards [hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with t (h : E.page.m t / (1+(t:ℝ))^2 < (1:ℝ)/4)
  have ht : 0 < (t:ℝ) := t.property
  rcases Nat.eq_zero_or_pos (E.page.m t) with hm|hm
  · simp [hm]
  have hp : 1 ≤ (E.page.m t:ℝ) := by exact_mod_cast hm
  have hv : 1 < (t:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith

omit [HalfPlane] in
private theorem log_negation (z : ℂ) :
    logDeriv E.page.H (-z) = -logDeriv E.page.H z := by
  have : E.page.H ∘ (fun z => -z) = E.page.H := funext E.page_even
  have e := logDeriv_comp (f := E.page.H) (g := fun w => -w) (x := z)
    (E.page_H_entire _).differentiableAt (by fun_prop)
  rw [this] at e
  rw [e]
  simp

public theorem page_logDeriv_far (z : ℂ) (hz : 2 < z.re) :
    HasSum (fun t : Half => E.page.m t * (2*z) / (((t:ℝ):ℂ)^2 + z^2))
      (logDeriv E.page.H z) := by
  have hz₁ : Far z := Or.inl hz.le
  have hz₂ : Far (-z) := Or.inr (by rw [neg_re]; linarith)
  let f (w : ℂ) := (E.mf.ord w : ℂ) * dk z (-z) w
  have hh : HasSum f (logDeriv E.page.H z - logDeriv E.page.H (-z)) :=
    E.mf_had.hasSum hz₁ hz₂
  have hu := (hh.summable.comp_injective inj).hasSum
  let both := Sum.elim upper ((-·) ∘ upper)
  have hi : Function.Injective both := inj.sumElim (neg_injective.comp inj)
    (by
      intro t u h
      have := congrArg im h
      simp [upper] at this
      linarith [show 0 < (t:ℝ) from t.property, show 0 < (u:ℝ) from u.property])
  have hf (w : ℂ) (hw : w ∉ range both) : f w = 0 := by
    suffices h : E.mf.ord w = 0 by simp [f,h]
    by_contra h
    obtain ⟨hr,hne⟩ := E.mf_support h
    apply hw
    rcases hne.lt_or_gt with hneg|hpos
    · refine ⟨.inr ⟨-w.im,neg_pos.mpr hneg⟩, ?_⟩
      apply Complex.ext <;> simp [both,upper,hr]
    · refine ⟨.inl ⟨w.im,hpos⟩, ?_⟩
      apply Complex.ext <;> simp [both,upper,hr]
  let b := ∑' t, (f ∘ upper) t
  have hp : HasSum f (b+b) := by
    refine (hi.hasSum_iff hf).mp (HasSum.sum hu (hu.congr_fun fun t => ?_))
    change f (-upper t) = f (upper t)
    unfold f dk
    rw [mf_neg, show z - -upper t = -(-z - upper t) by ring,
      show -z - -upper t = -(z - upper t) by ring, inv_neg, inv_neg]
    ring
  have he : logDeriv E.page.H z = b := by
    rw [log_negation] at hh
    linear_combination hh.unique hp / 2
  rw [he]
  refine hu.congr_fun fun t => ?_
  have ht : (upper t).re ∈ Icc (0:ℝ) 1 := by simp [upper]
  have hm : (((t:ℝ):ℂ)^2 + z^2) = -((z - upper t) * (-z - upper t)) := by
    unfold upper
    linear_combination ((t:ℝ):ℂ)^2 * I_sq
  rw [Function.comp_apply]
  unfold f dk
  rw [mf_ord, Int.cast_natCast, hm, div_neg,
    inv_sub_inv (hz₁.sub_ne ht) (hz₂.sub_ne ht)]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
