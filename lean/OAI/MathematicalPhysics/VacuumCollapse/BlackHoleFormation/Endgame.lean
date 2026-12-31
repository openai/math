module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Thresholds
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Produce

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartShear

/-!
# Choosing the families

From the interfaces for

* realization of templates with pulse strength, core targeting and its law,
* exterior selection,
* spacetime construction,

here we implement the final choice. We also prove continuity and continuous
steering derivatives of the thresholds. This does *not* require canonical
choices or even continuous selection of all the objects in the existence proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

open SmoothBranching

open Set Filter
open scoped Topology

variable {N : ℕ}

open Pulse.Realize

/-- Produce a family from:

* a book of runs, near a given tilted prototype,
* a selector, giving scenarios for runs,
* the spacetime experiments realizing the scenario thresholds.

We can compare thresholds between realizations: the phases are intrinsic to the
solutions, and solutions with the same news agree. Hence even for arbitrary choices,
we can test C¹ dependence using nearby runs with the smoothness match from the book.
-/
private lemma family [InvariantAPI]
    {j k : ℕ} {P : Optics.Prototype N} {u : Optics.Tilt N}
    {l ρ δ : ℝ} (hl : l < 1) (hρ : 0 < ρ)
    (box : Ioo l 1 ×ˢ Metric.ball 0 ρ ⊆ Pulse.params)
    {good : Backdrop → Prop} {solve : Optics.Run → Optics.Scenario} {z z' : V 3} {r : ℝ}
    (sel : Optics.Selector solve good k P u δ l (Metric.ball 0 ρ) z z' r)
    {G : Mat 4 4} {mode : Mode} {q : ℕ} {T : SNews →L[ℝ] V q} {permit : Permit}
    (book : Library k P u δ G mode T permit)
    {params : Law.Parameters}
    (produce : ∀ f p fin (R : Optics.Run), R.Near k P u δ → R.Solo →
      permit f p fin R →
      ∃ sol, let e := Experiment.mk sol (solve R).B (solve R).C
        e.Valid j l (Metric.ball 0 ρ) f ∧ e.Law params l (Metric.ball 0 ρ) ∧
          ∀ z ∈ Ioo l 1 ×ˢ Metric.ball 0 ρ, HasADM (sol z).g (sol z).R (p z) fin) :
    ∃ F : Family, F.Valid j G mode T ∧ F.Laws mode params := by
  obtain ⟨C, U, p, ho, hz, hc, hp, run⟩ := book
  let W := U ∩ (C.work mode : Set SNews)
  let D : Set (V 3) := Metric.ball 0 ρ
  have build (s) (hs : s ∈ W) : ∃ e : Experiment,
      e.Valid j l D (fun z => (C.f s z).val) ∧ e.Law params l D ∧
        ∀ z ∈ Ioo l 1 ×ˢ D, HasADM (e.sol z).g (e.sol z).R (p s z) (mode.fine s) := by
    obtain ⟨R, hR, _⟩ := run s hs
    obtain ⟨nr, sr, pr⟩ := hR s hs
    obtain ⟨_, h⟩ := produce _ _ _ _ nr sr pr
    exact ⟨_, h⟩
  have : Nonempty Experiment := (build 0 ⟨hz, (C.work mode).zero_mem⟩).nonempty
  choose! ex hv laws adm using build
  have chart := hc.mono box (Subset.refl _)
  refine ⟨⟨l, ρ, U, C, ex⟩,
    ⟨hl, hρ, ho, hz, chart, ?_, hv, ?_, p, hp.mono box Subset.rfl, adm⟩, laws⟩
  · rintro rfl B hn hb hm
    exact chart.shear hl hb hn hm ho
  · intro s hs y hy
    obtain ⟨R, hR, reg⟩ := run s hs
    have eq (t) (ht : t ∈ W) (y) (hy : y ∈ D) :
        ((solve (R t)).B y, (solve (R t)).C y) = (ex t).levels y := by
      obtain ⟨nr, sr, pr⟩ := hR t ht
      obtain ⟨_, h, _⟩ := produce _ _ _ _ nr sr pr
      obtain ⟨hb, hc⟩ := h.thresholds (hv t ht) hy
      exact Prod.ext hb hc
    have hD : D ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have valid : ∀ᶠ t in 𝓝[W] s, (R t).Near k P u δ ∧ (R t).Solo := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(hR t ht).1, (hR t ht).2.1⟩
    apply (sel.tends (pure_le_nhdsWithin hs) valid reg y hy).congr
    · exact mem_of_superset (prod_mem_prod self_mem_nhdsWithin hD) (fun _ hp => eq _ hp.1 _ hp.2)
    · filter_upwards [hD] with y hy
      exact eq s hs y hy

public theorem endgame [Plan.API] [Optics.SelectAPI] [Physical.ProduceAPI]
    [InvariantAPI] : ReadingsTheorem := by
  -- Combine two requests on the regime of the exterior problems. Then we can
  -- select a tilt after tuning the prototype to the selection tolerance.
  obtain ⟨D, hD, k₀, templates⟩ := Plan.API.plan
  obtain ⟨E, hE, produce⟩ := Physical.ProduceAPI.experiment
  obtain ⟨k, hk, select⟩ :=
    Optics.SelectAPI.select (fun d => d ∈ D ∧ d ∈ E) k₀ (inter_mem hD hE)
  obtain ⟨N, t, ht, tune⟩ := templates k hk
  obtain ⟨ε, hε, pick⟩ := select N t ht
  obtain ⟨P, hp, realize⟩ := tune ε hε
  obtain ⟨u, l, z, z', hu, hl, hz, hz', selector⟩ := pick P hp

  -- Realize, targeting both birth and cloak generators to the desired dynamical
  -- region of the core. Choose ball and tolerance only after the caps are set.
  let Z := ({z, z'} : Set (V 3))
  obtain ⟨c, hc, rich⟩ := realize u hu Z (by simp [Z]) (by simp [Z, hz, hz'])
  refine ⟨c, hc, ?_⟩
  filter_upwards [rich, eventually_ge_atTop 200] with j setup hj
  obtain ⟨cap, hcap, row, w, low, hlow, hrow, prize, success, families, _⟩ := setup
  obtain ⟨δ, hδ, ρ, hρ, solve, sel⟩ := selector cap hcap
  have box : Ioo l 1 ×ˢ Metric.ball 0 ρ ⊆ Optics.box 3 :=
    fun _ h => ⟨⟨le_trans (by norm_num) (hl.1.trans h.1.1).le, h.1.2.le.trans (by norm_num)⟩,
      (Metric.mem_ball.mp h.2).le.trans hρ.2.le⟩
  refine ⟨w.parameters, prize, fun G hG mode q T => family hl.2 hρ.1 box sel
    (families δ hδ G hG mode T) ?_⟩

  -- Build the spacetime experiments. The scenarios supply late solutions
  -- with matching metrics, and runs supply the core and matching routes.
  rintro f p fin R nr sr ⟨a, ha, hlam, hreply, pins, via⟩
  have st := sel.tailored nr sr
  obtain ⟨_, route, comes⟩ := via box (fun z hz => (st.late z hz).1) st.agree
  have birth (y) (hy : y ∈ Metric.ball 0 ρ) :
      a.b.addr a.f.G ((solve R).birthAddress R y) ∈ w.safe := by
    apply pins.hit _ _ (st.early y hy).le
    · have seg := st.segment y hy
      exact nr.reg.A_unit _
        (box ⟨⟨seg.left, seg.between.trans seg.right⟩, hy⟩) _ seg.birth
    · exact Or.inl rfl
  have cloak (y) (hy : y ∈ Metric.ball 0 ρ) :
      a.b.addr a.f.G ((solve R).address R y) ∈ w.safe := by
    apply pins.hit _ _ (st.cloak y hy).le
    · have seg := st.segment y hy
      exact nr.reg.A_unit _
        (box ⟨⟨seg.left.trans seg.between, seg.right⟩, hy⟩) _ seg.contact
    · exact Or.inr rfl
  obtain ⟨sol, hv, law, adm⟩ :=
    produce hj ha hlam ⟨_, by omega, hrow.cert hreply⟩ (success _ hreply).2
      (success _ hreply).1
      Metric.isOpen_ball ⟨_, Metric.mem_ball_self hρ.1⟩ box nr.reg st.toValid
      (fun z hz => (st.late z hz).2) birth cloak route
  exact ⟨sol, hv, law, fun _ hz => adm _ hz _ _ (comes _ hz)⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
