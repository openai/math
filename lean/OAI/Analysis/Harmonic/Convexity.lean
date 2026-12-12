module

public import OAI.Analysis.Harmonic.Composition

/-!
# Translation-invariant Subharmonic implies convex
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

variable {f : ℂ → ℝ}

private theorem strip (h : Subharmonic f univ) (he : ∀ z, f z = f z.re)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 0 := by
  by_contra! hn
  obtain ⟨s, hs, hp⟩ := hn
  have hc := (continuousOn_univ.mp h.continuousOn).comp Complex.continuous_ofReal
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hc.continuousOn
  have htp : 0 < f t := hp.trans_le (hm hs)
  let S := Icc 0 1 ∩ {y : ℝ | f y = f t}
  have hS : IsClopen S := by
    refine ⟨isClosed_Icc.inter (isClosed_eq hc continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨⟨hyl, hyr⟩, hy : f _ = _⟩
    have hy' := htp.trans_eq hy.symm
    have hyi : Icc 0 1 ∈ 𝓝 y :=
      Icc_mem_nhds (hyl.lt_of_ne (by rintro rfl; simp [h0] at hy'))
        (hyr.lt_of_ne (by rintro rfl; simp [h1] at hy'))
    have hym : IsLocalMax f (y : ℂ) := by
      have hre : Tendsto Complex.re (𝓝 (y : ℂ)) (𝓝 y) := by
        simpa using Complex.continuous_re.tendsto (y : ℂ)
      exact (hre.eventually (eventually_mem_set.mpr hyi)).mono fun z hz =>
        (he z).le.trans ((hm hz).trans hy.ge)
    exact inter_mem hyi (((Complex.continuous_ofReal.tendsto y).eventually
      (h.of_localMax (by simp) hym)).mono fun _ hh => hh.trans hy)
  have hbad : (0 : ℝ) ∈ S := hS.eq_univ ⟨t, ht, rfl⟩ ▸ mem_univ _
  exact htp.ne (by simpa [h0] using hbad.2)

theorem Subharmonic.convex_real (h : Subharmonic f univ) (he : ∀ z, f z = f z.re) :
    ConvexOn ℝ univ (fun t : ℝ => f t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  let g (z : ℂ) := (1 - z) * x + z * y
  let l (z : ℂ) := (1 - z) * f x + z * f y
  have hl : AnalyticOnNhd ℂ l univ := by unfold l; intro z _; fun_prop
  have hfg : Subharmonic (fun z => f (g z) + -(l z).re) univ :=
    (h.comp_analytic (φ := g) (by unfold g; intro z _; fun_prop) (mapsTo_univ _ _)).add
      (Subharmonic.harmonicOnNhd fun z hz => (hl z hz).harmonicAt_re.neg)
  have hh := strip hfg (fun z => by
    rw [he (g z), he (g z.re)]
    simp [g, l]) (by simp [g, l]) (by simp [g, l]) b ⟨hb, sub_nonneg.mp ha⟩
  rw [← sub_eq_add_neg, sub_nonpos] at hh
  simpa [g, l] using hh

end OAI.Analysis.Harmonic
