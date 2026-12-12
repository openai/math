module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Vertical
import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries

/-!
# Vertical analyticity for holomorphic coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Set Filter _root_.Topology

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
variable {ι : Type} [Fintype ι] {f : X → ℂ → ι → ℂ}

open Function

lemma joint (x) (hf : ∀ᶠ z in 𝓝[≠] 0, HolAt (uncurry f) (x,z))
    (hv : ∀ᶠ p in 𝓝 (x, (0:ℂ)), AnalyticAt ℂ (f p.1) p.2) :
    HolAt (uncurry f) (x,0) := by
  obtain ⟨n,e,h⟩ := CManifold.exists_dim x
  let i (p : Cn n × ℂ) := (e.symm p.1,p.2)
  have hi z : HolAt i (e x,z) :=
    ((e.symm_regAt (e.map_source h)).comp (f:=Prod.fst) (x:=(e x,z)) regAt_fst).prodMk regAt_snd
  have eq z : i (e x,z) = (x,z) := Prod.ext (e.left_inv h) rfl
  have t : AnalyticAt ℂ (uncurry f ∘ i) (e x,0) := by
    refine PurePeriod.vertical (0,1) ?_ ?_
    · filter_upwards [hf] with z hz
      simpa using holAt_iff.mp ((eq z ▸ hz).comp (hi z))
    · rw [← eq] at hv
      filter_upwards [(hi 0).continuousAt.eventually hv] with ⟨y,w⟩ hw
      change AnalyticAt ℂ (f (e.symm y)) w at hw
      simpa [comp_def,i] using hw.comp_of_eq (f:=fun z => w + z)
        (analyticAt_const.add analyticAt_id) (add_zero w)
  apply ((holAt_iff.mpr t).comp (f:=fun p => (e p.1,p.2)) (x:=(x,0))
     (((e.regAt h).comp regAt_fst).prodMk regAt_snd)).congr
  filter_upwards [continuousAt_fst.eventually (e.eventually_left_inv h)] with ⟨y,w⟩ hy
  exact congrArg (fun a => f a w) hy

lemma iter_vertical (x) (hf : HolAt (uncurry f) (x,0)) (n) :
    HolAt (fun y => iteratedDeriv n (f y) 0) x := by
  obtain ⟨m,e,h⟩ := CManifold.exists_dim x
  have t : AnalyticAt ℂ (uncurry fun z => iteratedDeriv n (f (e.symm z))) (e x,0) := by
    induction n with
    | zero =>
      simp only [iteratedDeriv_zero]
      rw [← e.left_inv h] at hf
      exact holAt_iff.mp (hf.comp (f:=fun p => (e.symm p.1,p.2)) (x:=(e x,0))
        (((e.symm_regAt (e.map_source h)).comp (f:=Prod.fst) (x:=(e x,(0:ℂ))) regAt_fst).prodMk regAt_snd))
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact (analyticAt_fderiv_snd_uncurry ih).clm_apply analyticAt_const
  apply ((holAt_iff.mpr t).comp (f:=fun y => (e y,0)) ((e.regAt h).prodMk regAt_const)).congr
  exact (e.eventually_left_inv h).mono fun _ hy => congrArg (fun y => iteratedDeriv n (f y) 0) hy

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
