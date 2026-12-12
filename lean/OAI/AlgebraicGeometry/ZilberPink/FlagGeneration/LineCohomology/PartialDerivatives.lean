module

public import OAI.NumberTheory.Transcendence.Geo.An.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Two-variable calculus

Uses/adapts OpenAI periods release (`Geo.An.Hadamard`,
analytic integral and approach/code around divDiff;
`MixedTate.Jets.PulseVariation`, second partials).
-/
open Metric Topology Filter Set
open OAI.NumberTheory.Transcendence
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {F G : ℂ × ℂ → X} {t z : ℂ}

omit [CompleteSpace X] in
lemma side (a : AnalyticAt ℂ F (t,z)) : AnalyticAt ℂ (fun s => F (s,z)) t :=
  a.comp (f := fun s => (s,z)) (analyticAt_id.prod analyticAt_const)

lemma mixed (a : AnalyticAt ℂ F (t,z))
    {v : ℂ → X} {g : ℂ → X}
    (h : ∀ᶠ w in 𝓝 z, HasDerivAt (fun s => F (s,w)) (v w) t)
    (k : ∀ᶠ s in 𝓝 t, HasDerivAt (fun w => F (s,w)) (g s) z)
    {x} (d : HasDerivAt g x t) : HasDerivAt v x z := by
  have l := (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have r := (hasDerivAt_const z t).prodMk (hasDerivAt_id' z)
  have f (u : ℂ × ℂ) :=
    (ContinuousLinearMap.apply ℂ X u).hasFDerivAt.comp _ a.fderiv.differentiableAt.hasFDerivAt
  have e : x = fderiv ℂ (fderiv ℂ F) (t,z) (1,0) (0,1) := by
    refine d.unique (((f (0,1)).comp_hasDerivAt t l).congr_of_eventuallyEq ?_)
    filter_upwards [k, l.continuousAt.eventually a.eventually_analyticAt] with s d' b
    exact d'.unique (b.differentiableAt.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z s).prodMk (hasDerivAt_id' z)))
  rw [e, a.contDiffAt.isSymmSndFDerivAt_of_omega (1,0) (0,1)]
  refine ((f (1,0)).comp_hasDerivAt z r).congr_of_eventuallyEq ?_
  filter_upwards [h, r.continuousAt.eventually a.eventually_analyticAt] with w d' b
  exact d'.unique (b.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w)))

lemma prim_sub (a : AnalyticAt ℂ G (t,z))
    (d : ∀ᶠ p in 𝓝 (t,z), HasDerivAt (fun w => F (p.1,w)) (G p) p.2) :
    AnalyticAt ℂ (fun p => F p - F (p.1,z)) (t,z) := by
  obtain ⟨r,rpos,h⟩ := Metric.mem_nhds_iff.mp (d.and a.eventually_analyticAt)
  let f (p : ℂ × ℂ) (u : ℝ) := (p.1,AffineMap.lineMap z p.2 u)
  have m {p u} (hp : p ∈ ball (t,z) r) (hu : u ∈ uIcc (0:ℝ) 1) :
      f p u ∈ ball (t,z) r := by
    rw [uIcc_of_le zero_le_one] at hu
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp ⊢
    exact ⟨hp.1, (convex_ball z r).mapsTo_lineMap (mem_ball_self rpos) hp.2 hu⟩
  let g p u := (p.2-z) • G (f p u)
  have c : ContinuousOn (Function.uncurry g) (ball (t,z) r ×ˢ uIcc 0 1) := by
    intro v hv
    exact ((continuousAt_fst.snd.sub continuousAt_const).smul
      ((h (m hv.1 hv.2)).2.continuousAt.comp (f := Function.uncurry f)
        (by simp only [f,AffineMap.lineMap_apply_module]; fun_prop))).continuousWithinAt
  refine (Analytic.analyticAt_intervalIntegral (ball_mem_nhds _ rpos) c ?_).congr ?_
  · intro p hp u hu
    refine (analyticAt_snd.sub analyticAt_const).smul
      ((h (m hp hu)).2.comp (f := fun p => f p u) ?_)
    simp only [f,AffineMap.lineMap_apply_module,← Complex.coe_smul]
    exact analyticAt_fst.prod (analyticAt_const.add (analyticAt_const.fun_mul analyticAt_snd))
  · filter_upwards [ball_mem_nhds (t,z) rpos] with p hp
    have k : ContinuousOn (g p) (uIcc 0 1) :=
      c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu => ⟨hp,hu⟩)
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => F (f p u))
      ?_ k.intervalIntegrable).trans (by simp [f])
    intro u hu
    have l : HasDerivAt (fun u => AffineMap.lineMap z p.2 u) (p.2-z) u := by
      simpa [AffineMap.lineMap_apply_module'] using
        (((hasDerivAt_id' u).smul_const (p.2-z)).add_const z)
    exact (h (m hp hu)).1.scomp u l
