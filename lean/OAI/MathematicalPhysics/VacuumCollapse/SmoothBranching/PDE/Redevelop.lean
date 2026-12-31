module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Redevelopment of a half-neighborhood

Extend a metric satisfying vacuum through one side of a slice by solving a
reduced system, with the gauge chosen to reproduce the old metric. Cf. V Q2.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

open SmoothBranching.Extensions
open _root_.Filter _root_.Set Ein
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

private lemma restrict_left {g : V 4 → Mat 4 4} {K} {t : ℝ}
    (h : Depends g K {y | y 0 = t}) :
    Depends g (K ∩ {y | y 0 ≤ t}) {y | y 0 = t} := by
  intro x hx
  obtain ⟨k, hc, hxk, hs, a, hstep⟩ := h x hx.1
  refine ⟨k ∩ {y | y 0 ≤ t}, hc.inter_right
    (isClosed_le (continuous_apply 0) continuous_const), ⟨hxk, hx.2⟩,
    inter_subset_inter_left _ hs, a, fun p hp => ?_⟩
  rcases show p 0 < t ∨ p 0 = t from lt_or_eq_of_le hp.2 with lt|eq
  · have n : {y : V 4 | y 0 ≤ t} ∈ 𝓝 p :=
      (continuous_apply 0).tendsto p (ge_mem_nhds lt)
    exact (hstep p hp.1).imp_left (Or.imp
      (fun q => ⟨q.1, q.2.inter (.of_mem_nhds n)⟩)
      (fun q => ⟨q.1, q.2.inter (.of_mem_nhds n)⟩))
  · exact .inr eq

private lemma zero_of_left {E : Type*} [Zero E] [TopologicalSpace E] [T2Space E]
    {f : V 4 → E} {x : V 4} {t : ℝ} (hx : x 0 ≤ t) (hc : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, y 0 < t → f y = 0) : f x = 0 := by
  have ht : Tendsto (fun a : ℝ => tx a (sp x)) (𝓝[<] (x 0)) (𝓝 x) := by
    have c : Continuous (fun a : ℝ => tx a (sp x)) := continuous_id.tx continuous_const
    simpa only [tx_sp] using ((c.tendsto (x 0)).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[<] _) _)
  refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp ht) tendsto_const_nhds ?_
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with a ha ha'
  apply ha
  rw [tx_zero]
  exact lt_of_lt_of_le ha' hx

public theorem redevelop [Evolution] [Reduction] [FinitePropagation]
    {g : V 4 → Mat 4 4} {x : V 4}
    (hg : ContDiffAt ℝ 50 g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hr : ∀ᶠ y in 𝓝 x, y 0 < x 0 → Coord.ricci g y = 0) :
    ∃ g', ContDiffAt ℝ 20 g' x ∧ ∀ᶠ y in 𝓝 x,
      Sliced (g' y) ∧ Coord.ricci g' y = 0 ∧ (y 0 ≤ x 0 → g' y = g y) := by
  have sx := hs.self_of_nhds
  -- Choose the gauge to be exact on the original metric.
  let S (y : V 4) := target (-gaugePrincipal (g y) (grad g y))
  have hS : ContDiffAt ℝ 31 S x :=
    ((gaugePrincipal_cd (hg.of_le (by decide)) (hg.grad (by decide)) sx.det_ne).neg.prodMk
      contDiffAt_const)
  have hC (y) : C S g y = 0 := (gauge_target ..).trans (add_neg_cancel _)
  obtain ⟨u, hu⟩ := Evolution.solve_local 0 (n := 20) (by decide) (by decide)
    (hS.eventually (by decide)) ((hg.of_le (by decide)).eventually (by decide))
    (hs.mono fun _ h => h.isSymm) sx
  refine ⟨u, hu.self_of_nhds.1, ?_⟩

  have hS₂ := (hS.of_le (show 2 ≤ _ by decide)).eventually (by decide)
  have hg₂ := (hg.of_le (show 2 ≤ _ by decide)).eventually (by decide)
  have hF : ∀ᶠ y in 𝓝 x, y 0 < x 0 → FΛ 0 S g y = 0 := by
    filter_upwards [hr, hS₂, hg₂, hs.eventually_nhds] with y ry sy gy sy' using fun hy =>
      (ricci_iff 0 (sy.of_le (by decide))
        ⟨gy, sy'.mono fun _ h => h.isSymm, sy'.self_of_nhds.det_ne⟩
        (.of_forall hC)).mp ((ry hy).trans (zero_smul ..).symm)

  -- Uniqueness on a truncated dependence neighborhood.
  have match_left : ∀ᶠ y in 𝓝 x, y 0 ≤ x 0 → u y = g y := by
    obtain ⟨K, hn, hK, hdep⟩ := Depends.germ hg.continuousAt sx
      (hu.and (hS₂.and (hg₂.and (hs.and hF.eventually_nhds))))
    filter_upwards [hn] with y hy
    intro ht
    refine (Evolution.unique (S := S) (g' := u) 0
      (fun _ h => (hK h.1).2.1)
      (fun _ h => (hK h.1).2.2.1)
      (fun _ h => (hK h.1).1.1.of_le (by decide))
      (fun _ h => (hK h.1).2.2.2.1)
      (fun _ h => (hK h.1).1.2.1)
      ?_ (restrict_left hdep) ?_ y ⟨hy, ht⟩).1.symm
    · intro z hz
      obtain ⟨uz, Sz, gz, sz, fz⟩ := hK hz.1
      rw [uz.2.2.1]
      exact zero_of_left hz.2
        (FΛ_regular (k := 0) 0 (Sz.of_le (by decide)) gz sz.det_ne).continuousAt fz
    · intro z hz
      have eq := (hK hz.1.1).1.2.2.2 hz.2
      exact ⟨eq.1.symm, eq.2.symm⟩

  -- The gauge-constraint data vanish on the initial slice by this
  -- one-sided equality; propagate, now in a full neighborhood.
  have hleft : ∀ᶠ y in 𝓝 x,
      y 0 < x 0 → (C S u y, grad (C S u) y) = 0 := by
    filter_upwards [match_left.eventually_nhds] with y hy
    intro lt
    have e : u =ᶠ[𝓝 y] g :=
      ((continuous_apply 0).tendsto y |>.eventually (ge_mem_nhds lt)).mp hy
    have ec : C S u =ᶠ[𝓝 y] fun _ => 0 :=
      e.eventually_nhds.mono fun _ h => (C_congr .rfl h).trans (hC _)
    exact Prod.ext ec.eq_of_nhds ((grad_congr ec).trans (grad_const _ _))

  obtain ⟨K, hn, hK, hdep⟩ := Depends.germ hu.self_of_nhds.1.continuousAt
    hu.self_of_nhds.2.1 (hS₂.and (hu.eventually_nhds.and hleft.eventually_nhds))
  filter_upwards [hn, hu, match_left] with y hy uy my
  refine ⟨uy.2.1, ?_, my⟩
  refine (Evolution.vanish 0
    (fun _ h => (hK h).1)
    (fun _ h => (hK h).2.1.self_of_nhds.1.of_le (by decide))
    (fun _ h => (hK h).2.1.mono fun _ hu' => hu'.2.1)
    (fun _ h => (hK h).2.1.mono fun _ hu' => hu'.2.2.1) hdep ?_ y hy).2.2.trans (zero_smul ..)
  intro z hz
  obtain ⟨Sz, uz, cz⟩ := hK hz.1
  have u0 := uz.self_of_nhds
  have Creg := C_regular Sz (u0.1.of_le (by decide)) u0.2.1.det_ne
  have eq := zero_of_left (le_of_eq hz.2)
    (Creg.continuousAt.prodMk (Creg.grad (k := 1) (by decide)).continuousAt) cz
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
