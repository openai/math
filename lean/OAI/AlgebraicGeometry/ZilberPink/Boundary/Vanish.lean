/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Topology.OpenPartialHomeomorph.Continuity
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/

module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Holomorphic extension for quadratically vanishing functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

open Analytic Filter Topology Asymptotics

private lemma diff {n : ℕ} {x : Cn n} {b g : Cn n → ℂ} {C : ℝ}
    (hb : HolAt b x) (hg : b x ≠ 0 → HolAt g x) (hd : ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ C) :
    DifferentiableAt ℂ (fun y => b y ^ 2 * g y) x := by
  by_cases h : b x = 0
  · have d := hb.analyticAt.differentiableAt.hasFDerivAt
    have d' : HasFDerivAt (fun y => b y ^ 2) (0 : _ →L[ℂ] _) x := by
      simp only [pow_two]
      convert! d.mul d using 1
      ext
      simp [h]
    rw [hasFDerivAt_iff_isLittleO] at d'
    refine ⟨0,hasFDerivAt_iff_isLittleO.mpr (IsBigO.trans_isLittleO ?_ d')⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [hd] with y hy
    simp only [h, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero,
      zero_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm ..)
  · exact ((hb.pow 2).mul (hg h)).analyticAt.differentiableAt
lemma holAt_vanishing {M : Type} [TopologicalSpace M] [Plots M] [CManifold M]
    {x : M} {b g : M → ℂ} {C : ℝ} (hb : HolAt b x)
    (hg : ∀ᶠ y in 𝓝 x, b y ≠ 0 → HolAt g y)
    (hd : ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ C) :
    HolAt (fun y => b y ^ 2 * g y) x := by
  obtain ⟨e,hx⟩ := hasDim_cdim x
  have hs := e.symm_regAt (e.map_source hx)
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by simpa [e.left_inv hx] using hs.continuousAt.tendsto
  have h : HolAt (fun z => b (e.symm z) ^ 2 * g (e.symm z)) (e x) := by
    rw [holAt_iff, Analytic.analyticAt_iff]
    filter_upwards [hs.eventually, ht.eventually hb.eventually, ht.eventually hg,
      (ht.eventually hd).eventually_nhds] with z he hb hg hd
    exact diff (hb.comp he) (fun h => (hg h).comp he) hd
  exact (h.comp (e.regAt hx)).congr ((e.eventually_left_inv hx).mono fun y h => by simp [h])

end OAI.AlgebraicGeometry.ZilberPink.AG
