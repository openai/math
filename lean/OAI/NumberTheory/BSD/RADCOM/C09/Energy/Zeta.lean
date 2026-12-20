module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula
import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth

/-!
# Scalar ramp estimate

Input effective PNT, available in the seed proof. Use its continued
scalar kernel identity to exclude zeros off the line; then apply
the integrated explicit formula.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar

open OAI.NumberTheory.HeckeWeil.E1
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.Window
open OAI.NumberTheory.RankCircuits.HW.Scalar

attribute [local instance] OAI.NumberTheory.RankCircuits.Zeta.ratGal

lemma at_real (x : ℝ) : X x ≠ 0 := by
  simpa [X] using Zeta.no_real_zero (x+1/2)

lemma entire : Entire X := ⟨X_diff, _, at_real 0⟩

lemma even (s : ℂ) : X (-s) = X s := by
  rw [X, show -s+1/2 = 1-(s+1/2) by ring, Zeta.xi_symm]
  rfl

lemma growth : SmallGrowth X := by
  obtain ⟨C,hC,h⟩ := Zeta.growth ℚ
  intro ε he
  have ht : Tendsto (fun j : ℕ => C * ((j+1 : ℝ)/2^j)) atTop (𝓝 0) := by
    have hp := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
    simpa [add_div] using ((hp 1).add (hp 0)).const_mul C

  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds he))
  refine ⟨ε * ((2:ℝ)^n)^2, fun z => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ max ((2:ℝ)^n) ‖z‖ from (one_le_pow₀ (by norm_num)).trans (le_max_left ..))
    (by norm_num : (1:ℝ) < 2)
  have hjn : n ≤ j := Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num)).mp
    ((le_max_left ..).trans_lt hj'))
  have hz : ‖z+1/2‖ ≤ 4*(2:ℝ)^j := by
    rw [pow_succ] at hj'
    refine (norm_add_le ..).trans ?_
    norm_num
    linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2),
      le_max_right ((2:ℝ)^n) ‖z‖]
  refine (h j _ hz).trans (Real.exp_le_exp.mpr ?_)
  have hjc : C * ((j+1 : ℝ)/2^j) ≤ ε := hn j hjn
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hjc
  calc
    _ ≤ ε * (2^j)^2 := by
      rw [Zeta.bill, ← mul_assoc, sq, ← mul_assoc ε]
      gcongr
    _ ≤ _ := by
      rw [← mul_add]
      gcongr
      rcases le_max_iff.mp hj with hj|hj
      · exact le_add_of_le_of_nonneg (by gcongr) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)


/-! ## Excluding zeros via cleared derivative identity -/

def U (z : ℂ) := (z-1/2) * moment z

def V (z : ℂ) : ℂ :=
  ((g (z+1/2) * (z-1/2) + 1) - (z-1/2)*(one.hi univ).tone z) * moment z -
  tentMoment * (1 + (z-1/2)/(z+1/2)) -
  (z-1/2)*xlap (OAI.NumberTheory.RankCircuits.Window.Z univ) z

lemma identity (hp : PNT.Effective) {z : ℂ} (hz : 0 < z.re) :
    deriv X z * U z = X z * V z := by
  have h := cleared (S := univ) (by simp) (z_poly _ (by simp) hp) hz
  unfold rhs a b num D at h
  rw [show deriv X z = deriv (Zeta.xi ℚ) (z+1/2) from deriv_comp_add_const _ _ _, U, V]
  linear_combination h

lemma g_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ g z := by
  have hall : DifferentiableOn ℂ (Zeta.regular ℚ) {s | 0 < s.re} :=
    fun _ hs => (Zeta.regular_jet ℚ hs).hd.differentiableAt.differentiableWithinAt
  have ha := hall.analyticOnNhd (DirSeries.half_open _) z hz
  exact (ha.deriv.div ha (Zeta.regular_jet ℚ hz).nz).differentiableAt

lemma U_analytic : AnalyticOnNhd ℂ U {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (DirSeries.half_open _)
  intro z hz
  exact ((differentiableAt_id.sub_const _).mul
    (moment_regular hz).2).differentiableWithinAt

lemma V_analytic (hp : PNT.Effective) : AnalyticOnNhd ℂ V {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (DirSeries.half_open _)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  change 0 < z.re at hz
  have hg : 0 < (z+1/2).re := by simp; linarith
  have hg' : DifferentiableAt ℂ (fun s => g (s+1/2)) z :=
    (g_diff hg).comp z (differentiableAt_id.add_const _)
  have hn : z+1/2 ≠ 0 := fun e => by rw [e] at hg; simp at hg
  have hm := (moment_regular hz).2
  have ht := one.hi_tone_diff univ (by simp) hz.le
  have hl := xlap_diff (continuous_Z univ) (z_poly _ (by simp) hp) hz
  unfold V
  fun_prop (disch := assumption)

lemma right (hp : PNT.Effective) {z : ℂ} (hz : 0 < z.re) : X z ≠ 0 := by
  by_cases h : z = 1/2
  · rw [h]; simpa using at_real (1/2)
  have hu : U z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h) (moment_regular hz).1
  have eq : deriv X * U =ᶠ[𝓝 z] X * V := by
    filter_upwards [(DirSeries.half_open 0).mem_nhds hz] with s hs
    exact identity hp hs
  intro he
  have hX := entire.ana z trivial
  have hd : analyticOrderAt (deriv X) z + 1 = analyticOrderAt X z := by
    simpa [he] using hX.analyticOrderAt_deriv_add_one
  have ho := analyticOrderAt_congr eq
  rw [analyticOrderAt_mul hX.deriv (U_analytic z hz),
    analyticOrderAt_mul hX (V_analytic hp z hz),
    (U_analytic z hz).analyticOrderAt_eq_zero.mpr hu, add_zero] at ho
  have hle : analyticOrderAt X z ≤ analyticOrderAt (deriv X) z := by
    rw [ho]; exact le_self_add
  have hle' : analyticOrderAt X z + 1 ≤ analyticOrderAt X z :=
    (add_le_add_left hle 1).trans_eq hd
  rw [← ENat.natCast_toNat (entire.finite_ord z)] at hle'
  exact (Nat.not_succ_le_self _ (by exact_mod_cast hle' :
    (analyticOrderAt X z).toNat + 1 ≤ (analyticOrderAt X z).toNat))


lemma spectral (hp : PNT.Effective) : Spectral X 0 where
  diff := X_diff
  symmetry := ⟨1, one_ne_zero, fun z => by rw [even,one_mul]⟩
  zeros z hz := by
    rcases lt_trichotomy z.re 0 with h|h|h
    · exact (right hp (show 0 < (-z).re by simpa) ((even z).trans hz)).elim
    · exact h
    · exact (right hp h hz).elim
  growth := growth
  center := by
    have : X 0 ≠ 0 := by simpa using at_real 0
    rw [analyticOrderNatAt, (entire.ana 0 trivial).analyticOrderAt_eq_zero.mpr this]
    rfl

lemma completion (hp : PNT.Effective) : Completion one 1 0 := by
  refine ⟨X, Zeta.C ℚ, 1/2, 2, spectral hp, by norm_num, Or.inr rfl, fun s hs => ?_⟩
  have hz : 1 < ((s:ℂ)+1/2).re := by simp; linarith [hs.gt_one]
  have hd : logDeriv X s = Zeta.formGrad ℚ (s+1/2) := by
    unfold X
    rw [← (Zeta.xi_jet ℚ hz).logDeriv_eq, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  rw [tone, hd, Zeta.formGrad, Zeta.d_rat, Zeta.k_rat, arch, poles,
    show (s:ℂ)+1/2-1 = s-1/2 by ring]
  have inv (x : ℝ) : (1/(x:ℂ)).re = 1/x := by rw [← Complex.ofReal_one, ← Complex.ofReal_div]; rfl
  have h₁ := inv (s+1/2)
  have h₂ := inv (s-1/2)
  push_cast at h₁ h₂
  simp only [Complex.add_re, Complex.sub_re, h₁, h₂]
  simp
  ring

public theorem bound (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  have ha : Agrees one (fun _ _ => 1) := Eventually.of_forall fun _ _ _ => rfl
  simpa only [one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero, Energy.polar] using
    coarse_ramps (completion hp) ha h

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar
