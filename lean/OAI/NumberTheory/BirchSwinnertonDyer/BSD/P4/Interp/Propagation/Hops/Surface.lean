module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

/-!
# Curve points as surfaces
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

variable {X : Sch ℂ} [X.IsCurve]

attribute [local instance] Sch.smooth_dim_curve Sch.integral_curve Sch.proper_curve

public scoped instance : Surface (X.pts ℂ) where
  atlas := {c | X.IsAnalyticChart c.symm}
  cover x := by
    obtain ⟨e, hx, -, he⟩ := X.exists_chart_one x
    exact ⟨e.symm, he, hx⟩
  compat := by
    intro c hc d hd z hz ht
    exact Sch.IsAnalyticChart.analytic hd ht (Sch.IsAnalyticChart.symm_analyticPtAt hc hz)

public lemma hol_iff {d : ℂ → X.pts ℂ} {z} :
    HolAt d z ↔ X.AnalyticPtAt d z := by
  obtain ⟨c, hc, h⟩ := Surface.cover (d z)
  let p := (Surface.patch hc).symm
  change Sch.IsAnalyticChart c.symm at hc
  constructor
  · intro hd
    exact (hc h hd.continuousAt).mpr (holAt_complex.mp ((p.holAt h).comp hd))
  · intro hd
    exact ((p.étAt h).comp_holAt_iff hd.continuousAt).mp (holAt_complex.mpr (hc.analytic h hd))

open BasisRatio

public lemma gr_hol {L : LineBundle X} {s : L.Section} {d : ℕ}
    (v : (L^d).Section) {x : X.pts ℂ} (hx : On s x) :
    HolAt (gr s v) x := by
  obtain ⟨c, hc, rfl⟩ := exists_chart_zero x
  rw [← (c.étAt hc).holAt_comp_iff, holAt_complex]
  exact gr_analytic _ (hol_iff.mp (c.holAt hc)) hx

public scoped instance : T2Space (X.pts ℂ) := X.t2Space_pt _
public scoped instance : CompactSpace (X.pts ℂ) :=
  X.compactSpace_pt_of_universallyClosed _
public scoped instance : ConnectedSpace (X.pts ℂ) := X.connected_complex

/-- The simple-order calculation behind a radial disk being a chart. -/
lemma radial_deriv {z : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f (g z))
    (hg : AnalyticAt ℂ g z) {m : ℕ} (hm : 0 < m)
    (e : f ∘ g =ᶠ[𝓝 z] fun w => w^m)
    (h0 : z = 0 → (m : ℕ∞) ≤ analyticOrderAt f (g z)) : deriv g z ≠ 0 := by
  by_cases h : z = 0
  · subst z
    have a := hf.analyticOrderAt_comp hg
    rw [← hg.analyticOrderAt_deriv_add_one,
      analyticOrderAt_congr (g := id ^ m) e,
      analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one] at a
    apply hg.deriv.analyticOrderAt_eq_zero.mp
    by_contra hd
    have : (m : ℕ∞) * (1 + 1) ≤ (m : ℕ∞) :=
      (mul_le_mul' (h0 rfl) (add_le_add_left (Order.one_le_iff_ne_zero.mpr hd) 1)).trans a.ge
    have : m * (1 + 1) ≤ m := by exact_mod_cast this
    omega
  · intro he
    have a := deriv_comp z hf.differentiableAt hg.differentiableAt
    simp [e.deriv_eq, he, hm.ne', h] at a

/-- A radial disk is étale: at zero the algebraic order is a lower bound
for the analytic order of the ratio on any chart through the point. -/
public lemma radial_etale {L : LineBundle X} {s t : L.Section}
    {d : ℂ → X.pts ℂ} {r : ℝ} (hd : ∀ z ∈ ball 0 r, X.AnalyticPtAt d z)
    {m : ℕ} (hm : 0 < m) (ho : t.order (d 0) = m)
    (h : ∀ z ∈ ball 0 r, On s (d z) ∧ ratio s t (d z) = z^m) :
    ÉtOn d (ball 0 r) := by
  intro z hz
  have hd' := hol_iff.mpr (hd z hz)
  obtain ⟨c, hc⟩ := exists_chart (d z)
  let f := ratio s t ∘ c
  let g := c.symm ∘ d
  have e : c (g z) = d z := c.right_inv hc
  have ha : X.AnalyticPtAt c (g z) := hol_iff.mp (c.holAt (c.map_target hc))
  have hb : On s (c (g z)) := e.symm ▸ (h z hz).1
  have hf : AnalyticAt ℂ f (g z) := ratio_analytic t ha hb
  have hg : AnalyticAt ℂ g z := holAt_complex.mp ((c.symm.holAt hc).comp hd')
  rw [← (c.symm.étAt hc).comp_étAt_iff hd'.continuousAt, étAt_complex]
  refine ⟨hg, radial_deriv hf hg hm ?_ ?_⟩
  · filter_upwards [hd'.continuousAt.eventually (c.target_mem_nhds hc),
      isOpen_ball.eventually_mem hz] with w hw hw'
    exact (congrArg _ (c.right_inv hw)).trans (h w hw').2
  · rintro rfl
    obtain ⟨u, hu, -, hc', -⟩ := exists_taylor_frame ha hb
    have hc'' : u.coord t = taylor (g 0) f := hc' t
    rw [← ho, ← order_taylor hf, ← hc'']
    exact t.order_le u.point (hu.trans e) u.frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
