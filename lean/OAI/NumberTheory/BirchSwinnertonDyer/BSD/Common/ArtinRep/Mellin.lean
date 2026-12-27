module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Converse.Converse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Gamma

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Poisson
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open P1 P3.Annihilator Complex Filter Set MeasureTheory
open scoped Real ComplexConjugate Topology

/-!
# Vertical rapid decay

The Poisson sum has nonnegative terms to the right of the critical line,
by RH. Thus norm on any symmetric strip is controlled by norm on the
right boundary.
-/

section
open MFunc

variable {f : MFunc} (hh : f.Had) (hr : ∀ z, f.ord z ≠ 0 → z.re = 1/2)
  (hd : Differentiable ℂ f) (he : f.FE)
include hh hr hd he

private lemma ld_nonneg {s : ℂ} (hs : 1/2 < s.re) :
    0 ≤ (logDeriv f s).re := by
  have e : f.ord s = 0 := not_not.mp (mt (hr s) hs.ne')
  rw [← reg_eq e, ← (hh.hasSum_pk he s).tsum_eq]
  refine tsum_nonneg fun z => ?_
  by_cases hz : f.ord z = 0
  · simp [hz]
  exact mul_nonneg (by exact_mod_cast ord_nonneg.mpr (hd.analyticAt z))
    (pk_nonneg ((hr z hz).le.trans hs.le))


private lemma mono (y : ℝ) :
    MonotoneOn (fun x => ‖f (vert x y)‖ ^ 2) (Ici (1/2)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => 2 * inner ℝ (f (vert x y)) (deriv f (vert x y))) (convex_Ici _)
  · exact ((hd.continuous.comp (by unfold vert; fun_prop)).norm.pow 2).continuousOn
  · intro x _
    have h : HasDerivAt (fun x => f (vert x y)) (deriv f (vert x y)) x := by
      have t := (hd (vert x y)).hasDerivAt.scomp (x:ℂ) ((hasDerivAt_id' _).add_const (I*y))
      simpa [vert,Function.comp_def] using t.comp_ofReal
    exact h.norm_sq.hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    have hz : 1/2 < (vert x y).re := by rw [vert_re]; exact hx
    have hn := ord_zero.mp (not_not.mp (mt (hr _) hz.ne'))
    have h := mul_nonneg (ld_nonneg hh hr hd he hz) (normSq_nonneg (f (vert x y)))
    apply mul_nonneg (by positivity)
    rw [Complex.inner]
    rw [logDeriv_apply,← show ∀ (z : ℂ) (x : ℝ), (z * x).re = z.re * x from fun _ _ => by simp,← mul_conj,← mul_assoc,div_mul_cancel₀ _ hn] at h
    exact h


private lemma boundary {σ : ℝ} (s : ℂ) (hs : s.re ≤ σ) (hs' : 1 - s.re ≤ σ) :
    ‖f s‖ ≤ ‖f (vert σ s.im)‖ := by
  have aux {z : ℂ} (hz : 1/2 ≤ z.re) (hw : z.re ≤ σ) :
      ‖f z‖ ≤ ‖f (vert σ z.im)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := mono hh hr hd he z.im hz (hz.trans hw) hw
    beta_reduce at h
    rwa [show vert z.re z.im = z by apply Complex.ext <;> simp] at h
  by_cases hz : 1/2 ≤ s.re
  · exact aux hz hs
  have t := aux (z:=1-conj s) (by simp; linarith) (by simpa using hs')
  rw [← norm_conj,← reflected_apply] at t
  obtain ⟨u,hu,e⟩ := he
  rw [e,const_mul_apply,norm_mul,hu] at t
  simpa using t

private lemma rapid (h : ∀ σ : ℝ, 3 < σ → RapidOn f {z | z.re = σ}) : Rapid f := by
  refine ⟨hd, fun a k => ?_⟩
  let σ := |a| + 4
  obtain ⟨C,hC,hb⟩ := h σ (by unfold σ; linarith [abs_nonneg a]) k
  refine ⟨C,hC,fun s hs => ?_⟩

  obtain ⟨lo,hi⟩ := abs_le.mp (show |s.re| ≤ a from hs)
  have ha := le_abs_self a
  apply le_trans _ (hb (vert σ s.im) (vert_re ..))
  gcongr
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← normSq_eq_norm_sq, normSq_apply, vert_re,vert_im]
    unfold σ
    nlinarith
  · exact boundary hh hr hd he s (by unfold σ; linarith) (by unfold σ; linarith)

end


/-! # Mellin inversion

Tsum and integral argument as in Annihilator/Dirichlet.
-/

open Modular UpperHalfPlane
open scoped ModularForm

variable (A : ArtinRep ℚ) (hd : A.dim = 2) (hc : A.character qbarConj = 0)
  (hi : A.invDim = 0)

private def ell := A.logConductor / 2

private def amp (n : ℕ) := Real.log n + Real.log (2*π) - A.ell

private def term (n : ℕ) (z : ℂ) := 2 * A.a n * exp (-z * A.amp n)

private lemma norm_term (n) (z : ℂ) :
    ‖A.term n z‖ = ‖A.term n z.re‖ := by simp [term,norm_exp]

include hd hc hi

private lemma expansion (z : ℂ) (hz : 3 < z.re) :
    Summable (fun n => A.term n z) ∧ xi A z = (∑' n, A.term n z) * Gamma z := by
  let K := exp (z * A.logConductor / 2) * (2 * (2*(π:ℂ)) ^ (-z))
  have ht : HasSum (fun n => A.term n z) (K * A.euler.L z) := by
    apply ((A.series hd hz).mul_left K).congr_fun
    intro n
    rcases eq_or_ne n 0 with rfl|hn
    · simp [term]
    have e : A.term n z =
        2 * A.a n * (exp (z * A.logConductor / 2) *
          ((2*(π:ℂ))^(-z)) * (n:ℂ)^(-z)) := by
      rw [cpow_def_of_ne_zero (by positivity : (n:ℂ) ≠ 0),
        cpow_def_of_ne_zero (by exact_mod_cast (show 2*π ≠ 0 by positivity) : (2*(π:ℂ)) ≠ 0), ← exp_add, ← exp_add]

      unfold term amp ell
      rw [ofReal_sub,ofReal_add, ofReal_log (by positivity),ofReal_log (by positivity)]
      push_cast
      ring_nf
    rw [e]; unfold K; ring
  have p : A.dPlus = 1 := by
    apply Nat.cast_injective (R:=ℂ)
    rw [dPlus_eq,hc,hd]; norm_num
  have m : A.dMinus = 1 := by have := A.dPlus_add_dMinus; omega
  refine ⟨ht.summable,?_⟩
  rw [ht.tsum_eq,xi_right A z (by linarith),raw,hi,pow_zero,Y,arch,p,m,pow_one,pow_one]
  unfold K
  rw [mul_assoc _ (Gammaℝ _),Gammaℝ_mul_Gammaℝ_add_one,Gammaℂ]
  ring


private lemma rapid_xi : Rapid (xi A) := by
  have h := artin_entire A
  erw [pole_mul_Lambda,xi_coind_self A] at h
  obtain ⟨-,hd',-, -,hr⟩ := h
  refine rapid (xi_had A)
    (fun z hz => hr z (not_not.mp (mt MFunc.ord_zero.mpr hz))) hd' (xi_fe A) (fun σ hs => ?_)
  refine (rapid_gamma (by linarith : 0 < σ)).mono
    (tsum_nonneg (L:=.unconditional _) (fun n => norm_nonneg (A.term n σ))) ?_
  rintro z (rfl : z.re = σ)
  obtain ⟨sm,e⟩ := A.expansion hd hc hi z hs
  rw [e,norm_mul]
  gcongr
  apply (norm_tsum_le_tsum_norm sm.norm).trans
  exact (tsum_congr (fun n => A.norm_term n z)).le


private def pt (t : ℝ) : ℍ :=
  ⟨Complex.I * Real.exp (t - A.ell), by simpa [-ofReal_exp] using Real.exp_pos _⟩

omit hd hc hi in
private lemma qp (t : ℝ) :
    Function.Periodic.qParam 1 (A.pt t) = Real.exp (-(2*π) * Real.exp (t - A.ell)) := by
  change exp (_ * (Complex.I * Real.exp _)/_) = _
  push_cast
  congr 1
  linear_combination (2 * π * exp ((t:ℂ)-A.ell)) * I_sq

private lemma invert (t : ℝ) (s : ℝ) :
    brom (xi A) s t = 2 * qsum 1 A.a (A.pt t) := by
  let σ : ℝ := 4
  have hs : 3 < σ := by norm_num [σ]
  have hp : 0 < σ := by linarith
  have ig : Integrable (fun y => Gamma (vert σ y)) := by
    refine (rapid_gamma hp).integrable (continuous_iff_continuousAt.mpr fun y => ?_)
    refine (differentiableAt_Gamma _ ?_).continuousAt.comp (continuous_vert σ).continuousAt
    intro n e
    have := congrArg Complex.re e
    rw [vert_re,neg_re,natCast_re] at this
    linarith
  let g (u : ℝ) y := exp (-vert σ y * u) * Gamma (vert σ y)
  let F (n : ℕ) y := A.term n (vert σ y) * g t y
  have eq n y : F n y = 2 * A.a n * g (t + A.amp n) y := by
    unfold F term g
    rw [ofReal_add,mul_add,exp_add]
    ring
  have iF (n) : Integrable (F n) := by
    rw [funext (eq n)]
    exact (integrable_exp ig _).const_mul _

  have sF : Summable (fun n => ∫ y, ‖F n y‖) := by
    have sm := (A.expansion hd hc hi σ (by simpa)).1
    apply (sm.norm.mul_right (∫ y, ‖g t y‖)).congr
    intro n
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y =>
      (show _ = ‖F n y‖ by unfold F; rw [norm_mul,A.norm_term n (vert σ y),vert_re]))
  have val (y) : exp (-vert σ y * t) * xi A (vert σ y) = ∑' n, F n y := by
    rw [(A.expansion hd hc hi _ (by simpa)).2,mul_left_comm,← tsum_mul_right]
  rw [(A.rapid_xi hd hc hi).shift s σ,brom]
  simp_rw [val]
  rw [← (hasSum_integral_of_summable_integral_norm iF sF).tsum_eq,← tsum_div_const,
    qsum, qp, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp_rw [eq]
  rw [integral_const_mul, mul_div_assoc]
  change 2 * A.a n * brom _ _ _ = _
  rw [brom_gamma hp,← mul_assoc]
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [← ofReal_pow,← Real.exp_nat_mul]
  congr 3
  rw [amp, Real.exp_add, Real.exp_sub, Real.exp_add,
    Real.exp_log (by positivity),Real.exp_log (by positivity), Real.exp_sub]
  ring


private lemma brom_fe :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ t : ℝ,
      qsum 1 (fun n => conj (A.a n)) (A.pt (-t)) = ε * exp t * qsum 1 A.a (A.pt t) := by
  obtain ⟨u,-,he⟩ := xi_fe A
  refine ⟨u,u.ne_zero,fun t => ?_⟩
  have hv (y : ℝ) :
      let z := vert (1/2) y
      conj (exp (-z * (-t:ℝ)) * xi A z) = u * exp t * (exp (-z * t) * xi A z) := by
    intro z
    have ez : 1 - conj z = z := by apply Complex.ext <;> simp [z]; norm_num
    have eq : conj (xi A z) = u * xi A z := by
      conv_lhs => rw [← ez, ← MFunc.reflected_apply, he, MFunc.const_mul_apply]
    have ee : conj (-z * (-t:ℝ)) = t + (-z * t) := by
      rw [ofReal_neg,neg_mul_neg,map_mul,conj_ofReal]
      linear_combination -(t:ℂ) * ez
    rw [map_mul,eq,← exp_conj,ee,exp_add]
    ring
  have hf : conj (brom (xi A) (1/2) (-t)) = u * exp t * brom (xi A) (1/2) t := by
    rw [brom,brom,map_div₀,← integral_conj]
    simp_rw [hv]
    rw [integral_const_mul,mul_div_assoc]
    rw [map_mul,map_ofNat,conj_ofReal]
  rw [A.invert hd hc hi,A.invert hd hc hi,map_mul,qsum,qp,conj_tsum] at hf
  simp only [map_mul,map_pow,conj_ofReal,map_ofNat] at hf
  rw [qsum,qp]
  linear_combination hf/2


omit hd hc hi in
private lemma ext_pt {f g} (hf : Controlled f) (hg : Controlled g)
    (e : ∀ t, f (A.pt t) = g (A.pt t)) : f = g := by
  have ht : Tendsto (fun t => (A.pt t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (A.pt 0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by unfold pt; change Continuous (fun _ => Complex.I * _); fun_prop)
        _).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    change Complex.I * _ ≠ Complex.I * _
    simpa [-ofReal_exp]
  let U := upperHalfPlaneSet
  have he : EqOn (f ∘ ofComplex) (g ∘ ofComplex) U := by
    have af := (UpperHalfPlane.mdifferentiable_iff.mp hf.holo).analyticOnNhd isOpen_upperHalfPlaneSet
    have ag := (UpperHalfPlane.mdifferentiable_iff.mp hg.holo).analyticOnNhd isOpen_upperHalfPlaneSet
    refine af.eqOn_of_preconnected_of_frequently_eq ag
      (convex_halfSpace_gt imLm.isLinear _).isPreconnected
      (show (A.pt 0 : ℂ) ∈ U from (A.pt 0).2) ?_
    intro h
    obtain ⟨t,h⟩ := (ht.eventually h).exists
    exact h (by simp [e])
  funext z
  simpa using he (show (z:ℂ) ∈ U from z.2)


open Auto

omit hd hc hi in
private lemma den (t : ℝ) :
    (A.N:ℂ) * A.pt t = exp t * (Complex.I * exp A.ell) := by
  have n : (A.N:ℂ) = exp (A.ell + A.ell) := by
    rw [← ofReal_add,← ofReal_exp,ell,← A.log_N]
    rw [add_halves,Real.exp_log (by exact_mod_cast A.N_pos)]
    push_cast; rfl
  change _ * (Complex.I * Real.exp _) = _
  rw [n,mul_left_comm,ofReal_exp,ofReal_sub,← exp_add,
    show (A.ell:ℂ) + A.ell + (t - A.ell) = t + A.ell by ring,exp_add]
  ring

omit hd hc hi in
private lemma fricke_pt (t : ℝ) :
    (Converse.W A.N).real • A.pt t = A.pt (-t) := by
  have h : (A.pt (-t):ℂ) = Complex.I * exp (-(t:ℂ) - A.ell) := by
    change Complex.I * _ = _
    push_cast; rfl
  apply UpperHalfPlane.ext
  rw [GQ.moeb,h]
  simp [den,exp_sub,exp_neg]
  field_simp
  simp


public theorem pairImpl :
    Converse.Pair A.N A.a (fun n => conj (A.a n)) := by
  obtain ⟨ε,hε,e⟩ := A.brom_fe hd hc hi
  have g₁ : PolyGrowth A.a :=
    PolyGrowth.of_isBigO (k:=2) (.of_bound 1
      (Eventually.of_forall fun n => by simpa using A.norm_a hd n))
  have g₂ : PolyGrowth (fun n => conj (A.a n)) :=
    PolyGrowth.of_isBigO (k:=2) (.of_bound 1
      (Eventually.of_forall fun n => by simpa using A.norm_a hd n))
  obtain ⟨q₁,c₁⟩ := g₁.qsum_spec zero_lt_one
  obtain ⟨q₂,c₂⟩ := g₂.qsum_spec zero_lt_one
  refine ⟨_,_,ε / (Complex.I * exp A.ell),
    div_ne_zero hε (mul_ne_zero I_ne_zero (exp_ne_zero _)), q₁,q₂,
    A.ext_pt (c₂.slashQ ..) (c₁.smul _) (fun t => ?_)⟩
  rw [GQ.slash_apply,A.fricke_pt,e]
  simp [den]
  field_simp
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
