module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Base

/-!
# Uniqueness from the L-series
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

theorem eq_page {P Q : Page} (ha : P.A = Q.A) (he : P.ε = Q.ε)
    (hr : P.r = Q.r) (hh : P.H = Q.H) : P = Q := by
  have hn : P.N = Q.N := by
    rw [A,A,div_left_inj' (by positivity),
      Real.sqrt_inj (by positivity) (by positivity)] at ha
    exact_mod_cast ha
  cases P; cases Q; exact Page.mk.injEq .. |>.mpr ⟨hn,he,hr,hh⟩

structure FE (P : Page) : Prop where
  pos : 0 < P.N
  entire : Differentiable ℂ P.H
  central : P.H 0 ≠ 0
  reflection (z : ℂ) : P.G (-z) = P.ε * P.G z

namespace FE
variable {P Q : Page}

private def k (P : Page) (z : ℂ) := (P.A:ℂ)^z
private def base (P : Page) (z : ℂ) := k P (-z) * P.G z
private def ratio (P : Page) (z : ℂ) := (k P z)^2 * P.ε

private theorem base_eq (P : Page) (z : ℂ) (hz : 0 < (1+z).re) :
    base P z = Gamma (1+z) * P.L (1+z) := by
  rw [base,k,G,L,u,add_sub_cancel_left]
  have := Gamma_ne_zero_of_re_pos hz
  field_simp

private theorem a_pos (hp : P.FE) : 0 < P.A := by
  have := hp.pos
  unfold A; positivity

private theorem kn (hp : P.FE) (z : ℂ) : k P z ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hp.a_pos.ne'))

private theorem kd (hp : P.FE) : Differentiable ℂ (k P) := by
  unfold k; fun_prop (disch := simp [hp.a_pos])

private theorem bd (hp : P.FE) : Differentiable ℂ (base P) := by
  have := hp.kd; have := hp.entire
  unfold base G; fun_prop

private theorem rd (hp : P.FE) : Differentiable ℂ (ratio P) :=
  (hp.kd.pow 2).mul_const _

private theorem flip (hp : P.FE) (z : ℂ) :
    base P (-z) = ratio P z * base P z := by
  rw [base,base,ratio,hp.reflection, neg_neg,
    show k P (-z) = (k P z)⁻¹ from cpow_neg _ _]
  have := hp.kn z
  field_simp

private theorem nz (hp : P.FE) :
    ∀ᶠ z in 𝓝[≠] 0, base P z ≠ 0 := by
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (hp.entire.continuous.continuousAt.eventually_ne hp.central)] with z hz h
  exact mul_ne_zero (hp.kn _) (mul_ne_zero (pow_ne_zero _ hz) h)

private theorem eps (hp : P.FE) : (P.ε:ℂ) ≠ 0 := by
  obtain ⟨z,hz⟩ := hp.nz.exists
  intro h
  apply hz
  simpa [ratio,h] using hp.flip (-z)

private theorem an {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    AnalyticOnNhd ℂ f univ := fun _ _ => h.analyticAt _

private theorem ratio_eq (hp : P.FE) (hq : Q.FE) (h : base P = base Q) :
    P.ε = Q.ε ∧ P.A = Q.A := by
  have e : ratio P = ratio Q := by
    apply (an hp.rd).eq_of_frequently_eq (an hq.rd) (z₀ := 0)
    apply Eventually.frequently
    filter_upwards [hp.nz] with z hz
    apply mul_right_cancel₀ hz
    rw [← hp.flip,h,hq.flip]
  have he : P.ε = Q.ε := by simpa [ratio,k] using congrFun e 0
  refine ⟨he,?_⟩
  have h1 := congrFun e 1
  rw [ratio,ratio,he] at h1
  have hs : P.A^2 = Q.A^2 := by
    have := mul_right_cancel₀ hq.eps h1
    simp only [k, cpow_one] at this
    exact_mod_cast this
  nlinarith [hp.a_pos,hq.a_pos]

private theorem ord (hp : P.FE) : analyticOrderAt P.G 0 = P.r := by
  have h : AnalyticAt ℂ P.G 0 := (analyticAt_id.pow _).mul (hp.entire.analyticAt _)
  refine h.analyticOrderAt_eq_natCast.mpr
    ⟨_,hp.entire.analyticAt _,hp.central, Eventually.of_forall fun z => ?_⟩
  simp [G]

theorem unique (hp : P.FE) (hq : Q.FE)
    (hl : ∀ s : ℂ, 3/2 < s.re → P.L s = Q.L s) : P = Q := by
  have h : base P = base Q := by
    apply (an hp.bd).eq_of_eventuallyEq (an hq.bd) (z₀ := 1)
    have hc : Continuous (fun z:ℂ => (1+z).re) := by fun_prop
    filter_upwards [(hc.tendsto 1).eventually
      (lt_mem_nhds (a := (3:ℝ)/2) (by norm_num))] with z (hz : 3/2 < _)
    rw [base_eq P z (by linarith), base_eq Q z (by linarith), hl _ hz]
  obtain ⟨he,ha⟩ := hp.ratio_eq hq h
  have hg : P.G = Q.G := by
    funext z
    have hz := congrFun h z
    rw [base,base,k,k,ha] at hz
    exact mul_left_cancel₀ (hq.kn _) hz
  have hr : P.r = Q.r := by
    have := hp.ord
    rw [hg,hq.ord] at this
    exact_mod_cast this.symm
  apply eq_page ha he hr
  apply (an hp.entire).eq_of_frequently_eq (an hq.entire) (z₀ := 0)
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hz' := congrFun hg z
  rw [G,G,hr] at hz'
  exact mul_left_cancel₀ (pow_ne_zero _ hz) hz'

end FE

end BSDSpec.Taylor.Page

namespace BSDSpec.Taylor.Records
variable {E : WeierstrassCurve ℚ} {P Q : Page}

theorem fe (h : Records E P) : P.FE :=
  ⟨h.positive,h.entire,h.central,h.reflection⟩

theorem unique (h : Records E P) (k : Records E Q) : P = Q :=
  h.fe.unique k.fe fun s hs => (h.matchesL s hs).trans (k.matchesL s hs).symm

end BSDSpec.Taylor.Records

namespace BSD.Common.EC

theorem page_fe (E : EC ℚ) : E.page.FE :=
  ⟨E.conductor_pos, fun z => (E.page_H_entire z).differentiableAt,
    E.page_H_ne,E.page_reflection⟩

theorem page_ext (E F : EC ℚ)
    (h : ∀ s : ℂ, 3/2 < s.re → E.entireL s = F.entireL s) : E.page = F.page := by
  apply E.page_fe.unique F.page_fe
  rw [page_L,page_L]
  exact h

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
