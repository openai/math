/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Meromorphic.Basic
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler, Stefan Kebekus

Mathlib.Topology.OpenPartialHomeomorph.Continuity
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Meromorphic
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Vertical
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Order

/-!
# Clearing poles
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic Set Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma ord_analytic {f : E × ℂ → ℂ} {x : E × ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (fun p : E × ℂ => iteratedDeriv n (fun z => f (p.1,z)) p.2) x := by
  induction n with
  | zero => simpa
  | succ n ih =>
    apply (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)).analyticAt _).comp
      ih.fderiv).congr
    filter_upwards [ih.eventually_analyticAt]
    rintro ⟨y,z⟩ h
    rw [iteratedDeriv_succ]
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z))).deriv.symm

omit [CompleteSpace F] in
lemma clear_line {a b : ℂ → ℂ} {f : ℂ → F} {n : ℕ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (h0 : a 0 = 0)
    (hf : AnalyticAt ℂ (fun z => b z • f z) 0) (hne : iteratedDeriv n b 0 ≠ 0) :
    AnalyticAt ℂ (fun z => (a z)^n • f z) 0 := by
  have lt : analyticOrderAt b 0 < (↑(n+1):ℕ∞) := by
    contrapose! hne
    exact ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hb).mp hne) _ (by omega)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt lt)
  rw [←hm] at lt
  obtain ⟨g,hg,hg0,eq⟩ := hb.analyticOrderAt_eq_natCast.mp hm.symm
  obtain ⟨p,hp⟩ := ha
  have hd := hp.has_fpower_series_dslope_fslope.analyticAt
  let d := dslope a 0
  have ae z : a z = z * d z := by simpa [d,h0] using (sub_smul_dslope a 0 z).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (by exact_mod_cast lt) : m ≤ n)
  apply ((((hd.pow m).mul (hp.analyticAt.pow k)).div hg hg0).smul hf).congr
  filter_upwards [eq,hg.continuousAt.eventually_ne hg0] with z he hz
  change (d z ^ m * a z ^ k / g z) • b z • f z = _
  simp only [← mul_smul, he, sub_zero, smul_eq_mul, ae]
  congr 1
  field_simp
  ring

open Metric

-- Similar to Shear.exists_good in OAI.NumberTheory.Transcendence.Geo.An.Noetherian
lemma ord_finite {b : E → ℂ} {x : E}
    (hb : AnalyticAt ℂ b x) (hne : ∃ᶠ y in 𝓝 x, b y ≠ 0) :
    ∃ v : E, analyticOrderAt (fun z : ℂ => b (x + z • v)) 0 ≠ ⊤ := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hb.eventually_analyticAt
  obtain ⟨y,hy,d⟩ := (hne.and_eventually (Metric.eventually_nhds_iff.mpr
    ⟨r/2, by positivity, fun _ h => h⟩)).exists
  let v := y-x
  refine ⟨v, fun h => hy ?_⟩
  have a : AnalyticOnNhd ℂ (fun z : ℂ => b (x + z • v)) (ball 0 2) := by
    intro z hz
    apply (he ?_).comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => x + z • v) z)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, show v = y-x from rfl,
      ← dist_eq_norm]
    nlinarith [mem_ball_zero_iff.mp hz, dist_nonneg (x := y) (y := x)]
  simpa [v] using a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (by simp)
    (analyticOrderAt_eq_top.mp h) (show (1:ℂ) ∈ ball (0:ℂ) 2 by norm_num)

lemma clear_model [FiniteDimensional ℂ E] {x : E} {a b : E → ℂ} {f : E → F}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hne : ∃ᶠ y in 𝓝 x, b y ≠ 0)
    (h : AnalyticAt ℂ (fun y => b y • f y) x)
    (off : ∀ᶠ y in 𝓝 x, a y ≠ 0 → AnalyticAt ℂ f y) :
    ∃ n : ℕ, AnalyticAt ℂ (fun y => (a y)^n • f y) x := by
  obtain ⟨v,hv⟩ := ord_finite hb hne
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hv
  let L y (z : ℂ) := y + z • v
  have hL y : AnalyticAt ℂ (L y) 0 := by unfold L; fun_prop
  have zL y : L y 0 = y := by simp [L]
  have bL := hb.comp_of_eq (hL x) (zL x)
  refine ⟨n, vertical v ?_ ?_⟩
  · have b0 := bL.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun e => hv (analyticOrderAt_eq_top.mpr e))
    have t : Tendsto (L x) (𝓝[≠] 0) (𝓝 x) := (zL x ▸ (hL x).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
    filter_upwards [b0,t.eventually h.eventually_analyticAt,t.eventually ha.eventually_analyticAt,
      t.eventually hb.eventually_analyticAt] with z nz hz az bz
    refine ((az.pow n).smul ((bz.inv nz).smul hz)).congr ?_
    filter_upwards [bz.continuousAt.eventually_ne nz] with y ny
    simp [inv_smul_smul₀ ny]
  · have dne : ∀ᶠ y in 𝓝 x, iteratedDeriv n (b ∘ L y) 0 ≠ 0 := by
      have a := ord_analytic (hb.comp_of_eq
        (show AnalyticAt ℂ (fun p : E × ℂ => L p.1 p.2) (x,0) from
          analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (zL x)) n
      exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        (a.continuousAt.eventually_ne
          ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero bL).mp hn.symm).2)
    filter_upwards [dne,off,ha.eventually_analyticAt,hb.eventually_analyticAt,h.eventually_analyticAt]
      with y d o ay by' hy
    by_cases h0 : a y = 0
    · exact clear_line (f := f ∘ L y) (ay.comp_of_eq (hL y) (zL y))
        (by'.comp_of_eq (hL y) (zL y)) (by simpa [zL]) (hy.comp_of_eq (hL y) (zL y)) d
    exact ((ay.pow n).smul (o h0)).comp_of_eq (hL y) (zL y)

end

public lemma Mer.clear {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
    [NormedSpace ℝ F] [Plots F] [IsHolModel F] {x : X} {f : X → F} {a : X → ℂ}
    (hf : Mer f x) (ha : HolAt a x)
    (off : ∀ᶠ y in 𝓝 x, a y ≠ 0 → HolAt f y) :
    ∃ n : ℕ, HolAt (fun y => (a y)^n • f y) x := by
  obtain ⟨b,hb,h⟩ := hf
  obtain ⟨e,he⟩ := hasDim_cdim x
  have m := e.map_source he
  have en : Filter.map e.symm (𝓝 (e x)) = 𝓝 x :=
    (e.symm.map_nhds_eq m).trans (by rw [e.left_inv he])
  have tr (f : X → ℂ) := (e.symm.regAt_comp_iff (k := .hol) (g := f) le_rfl m)
  have freq := hb.freq
  rw [← en, frequently_map] at freq
  obtain ⟨n,hn⟩ := clear_model (x := e x) (a := a ∘ e.symm) (b := b ∘ e.symm)
    (f := f ∘ e.symm)
    (((tr a).mpr (by rwa [e.left_inv he])).analyticAt)
    (((tr b).mpr (by rw [e.left_inv he]; exact hb.hol)).analyticAt)
    freq
    (((e.symm.regAt_comp_iff le_rfl m).mpr
      (show HolAt (fun y => b y • f y) _ from by rwa [e.left_inv he])).analyticAt) (by
      rw [←en, eventually_map] at off
      filter_upwards [off,e.symm.open_source.eventually_mem m] with z hz ez
      exact fun h0 => ((e.symm.regAt_comp_iff le_rfl ez).mpr (hz h0)).analyticAt)
  · refine ⟨n, ?_⟩
    rw [←e.left_inv he, ←e.symm.regAt_comp_iff le_rfl m]
    exact holAt_iff.mpr hn

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
