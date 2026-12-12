module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.FiniteGeneration
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.Analysis.GenericTuples

/-!
# Taylor application
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open PowerSeries Filter Metric _root_.Topology OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] [Algebra K ℂ] {f g : ℂ → ℂ}

abbrev At (f : ℂ → ℂ) := AnalyticAt ℂ f 0
abbrev T := taylorSeries 0

lemma series_dep [Countable K] (hf : At f) (hg : At g)
    (h : ∀ᶠ q in 𝓝[≠] 0, ¬ AlgebraicIndependent K ![f q,g q]) :
    Dep K (T f) (T g) := by
  let v q := ![f q,g q]
  have an i : At (fun q => v q i) := by fin_cases i; exact hf; exact hg
  obtain ⟨r,pos,hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all.mpr fun i => (an i).eventually_analyticAt)
  have gen := OAI.Analysis.eventually_generic_residual K isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected (f := v) (fun i _ h => hr h i)
  have nz : ∀ᶠ q : ℂ in residual ℂ, q ≠ 0 :=
    residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton (0:ℂ))
  have fr := mem_closure_iff_frequently.mp (dense_of_mem_residual (gen.and nz) 0)
  obtain ⟨q,⟨gen,ne⟩,ball,n⟩ := (fr.and_eventually ((eventually_mem_set.mpr
    (ball_mem_nhds (0:ℂ) pos)).and (eventually_nhdsWithin_iff.mp h))).exists
  intro ai
  apply n ne
  refine algebraicIndependent_iff.mpr fun p hp => algebraicIndependent_iff.mp ai p ?_
  have ve : ![T f,T g] = fun i => T (fun q => v q i) := by ext i : 1;fin_cases i <;> rfl
  rw [ve,← taylorSeries_aeval_mvPolynomial an,taylorSeries_congr _,taylorSeries_zero]
  filter_upwards [ball_mem_nhds (0:ℂ) pos] using gen ball p hp

abbrev four (q : ℂ) := q ^ 4

lemma at_four : At four := analyticAt_id.pow _

lemma At.comp4 (hf : At f) : At (f ∘ four) := hf.comp_of_eq at_four (by simp [four])

lemma T_four (hf : At f) : T (f ∘ four) = fourth (T f) := by
  rw [T,taylorSeries_comp_zero hf at_four (by simp [four])]
  unfold four; rw [fourth,
    expand_apply,taylorSeries_fun_pow (show At (fun q => q) from analyticAt_id)]
  simp

lemma ratio (hf : At f) (hg : At g) (ne : T g ≠ 0)
    (h : (T g).order ≤ (T f).order) :
    ∃ d, At d ∧ f =ᶠ[𝓝 0] d*g ∧ T f = T d * T g := by
  obtain ⟨n,en⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr ne)
  symm at en
  rw [en, T, order_taylorSeries hf] at h
  obtain ⟨a,ha,ea⟩ := (natCast_le_analyticOrderAt hf).mp h
  obtain ⟨b,hb,nz,eb⟩ := hg.analyticOrderAt_eq_natCast.mp
    ((order_taylorSeries hg).symm.trans en)
  have e : f =ᶠ[𝓝 0] (a/b)*g := by
    filter_upwards [ea,eb,hb.continuousAt.eventually_ne nz] with z az bz zn
    simp only [Pi.mul_apply, Pi.div_apply,az,bz,smul_eq_mul]
    rw [mul_left_comm,div_mul_cancel₀ _ zn]
  exact ⟨_,ha.div hb nz,e,(taylorSeries_congr e).trans (taylorSeries_mul (ha.div hb nz) hg)⟩

lemma quiet (hf : At f) (h : ¬ Rolling (T f)) :
    ∀ᶠ q in 𝓝 0, f q = f 0 :=
  (taylorSeries_eq_iff hf analyticAt_const).mp (by
    rw [taylorSeries_const,←constantCoeff_taylorSeries 0 f]
    exact of_quiet h)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
