module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Convergence of flows

Jet convergence along convergent runs (`flowCv_along`), and stability theorems establishing
convergence of the runs themselves. Here we need both

- continuous dependence in an open set where convergence of first metric jets holds
  (the limit metric is regular enough that its flow is unique; no uniform control on
  the derivative of the perturbed RHS is needed), and
- an along-path convergence criterion when positions have limits.

Our common tool is the "strip" argument. If along runs, at each test time in the interval,
the phase has a limit and the metric jets converge, the limit curve solves the limit
equation: derivatives have finite limits, forcing unique values for the limit trajectory at
each test time; then pass MVT estimates on subintervals to limits to read off the derivative.
For continuous dependence, use a tube bootstrapping
argument, applying the strip argument to any subinterval trapped in the tube. For the
along-path theorem, apply the strip when limits are only given for positions: use compactness
of directions and control the frequency factor via its logarithmic derivative.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ}

/-- Output comparing flows at converging triples (s, t, z). -/
structure FlowCv (k : ℕ∞)
    (G : ℋ (X (n+1) → Mat (n+1))) (μ : ℋ (X (n+1) → ℝ))
    (s t : ℋ ℝ) (z : ℋ (Phase n))
    (G₀ : X (n+1) → Mat (n+1)) (μ₀ : X (n+1) → ℝ)
    (s₀ t₀ : ℝ) (z₀ : Phase n) : Prop where
  seq : Ev (Flows G μ s t z)
  lim : Flows G₀ μ₀ s₀ t₀ z₀
  initial : Cv z z₀
  flow : CvJet k (fun q => Ray.flow G μ q.1 q.2.1 q.2.2) (s, t, z)
    (fun q => Ray.flow G₀ μ₀ q.1 q.2.1 q.2.2) (s₀, t₀, z₀)
  transport : CvJet k (fun q => Ray.transport G μ q.1 q.2.1 q.2.2) (s, t, z)
    (fun q => Ray.transport G₀ μ₀ q.1 q.2.1 q.2.2) (s₀, t₀, z₀)

variable {k : ℕ∞}
  {G : ℋ (X (n+1) → Mat (n+1))} {μ : ℋ (X (n+1) → ℝ)}
  {s t : ℋ ℝ} {z : ℋ (Phase n)}
  {G₀ : X (n+1) → Mat (n+1)} {μ₀ : X (n+1) → ℝ}
  {s₀ t₀ : ℝ} {z₀ : Phase n}

/-! ## Field convergence; allowing translations (the input need not converge) -/

open ContinuousLinearMap

lemma atEvent {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℋ (X (n+1) → H)} {g : X (n+1) → H}
    (h : CvJet k f (event t z) g (event t₀ z₀)) :
    CvJet k (fun q => f (event q.1 q.2)) (t, z) (fun q => g (event q.1 q.2)) (t₀, z₀) := /-impl-/ by
  let L : ℝ × Phase n →L[ℝ] X (n+1) :=
    (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((fst ..).prod ((fst ..).comp (snd ..)))
  exact (CvJet.preClm (x := (t, z)) (x₀ := (t₀, z₀)) L h :)

lemma cvJet_rhs (h : Ev (Good G μ t z)) (h₀ : Good G₀ μ₀ t₀ z₀)
    (hp : Cv z.2 z₀.2)
    (hg : CvJet (k+1) G (event t z) G₀ (event t₀ z₀))
    (hm : CvJet (k+1) μ (event t z) μ₀ (event t₀ z₀)) :
    CvJet k (uncurry (rhs G μ)) (t, z) (uncurry (rhs G₀ μ₀)) (t₀, z₀) := /-impl-/ by
  let L : ℝ × Phase n →L[ℝ] X n := (snd ..).comp (snd ..)
  have p := CvJet.preClm (x := (t, z)) (x₀ := (t₀, z₀)) L (CvJet.id (k := k) hp)
  have hk : k ≤ k+1 := by simp
  have f := (atEvent (hg.lower hk)).prodMk ((atEvent (hm.lower hk)).prodMk
    (p.prodMk ((atEvent (hg.fderivJet le_rfl)).prodMk (atEvent (hm.fderivJet le_rfl)))))
  have b := f.smooth ((rhsJet_reg h₀.metric.temporal h₀.rad _ _).lower le_top)
  refine b.congr ?_ ?_
  · evt [h] with h
    exact h.eventually.mono fun _ h => h.rhs_eq
  · exact h₀.eventually.mono fun _ h => h.rhs_eq

/-! ## Flow and transport jets along converging runs -/

-- begin internal

private lemma cvJet_transportOp (h₀ : Good G₀ μ₀ t₀ z₀)
    (c : CvJet k (uncurry (rhs G μ)) (t, z) (uncurry (rhs G₀ μ₀)) (t₀, z₀))
    (hg : CvJet (k+1) G (event t z) G₀ (event t₀ z₀)) :
    CvJet k (transportOp G μ) (t, z) (transportOp G₀ μ₀) (t₀, z₀) := by
  have v := c.smooth (g₀ := event 1) (by unfold event; est)
  have a := (atEvent (hg.lower (show k ≤ _ by simp))).smooth (g₀ := Mat.inv)
    (CAt.matInv (g := fun x => x) contDiffAt_id h₀.metric.temporal.lorentz.det)
  have b (i j l : Fin (n+1)) := ((atEvent (hg.pd i le_rfl)).apply j).apply l
  unfold transportOp conn christ
  simp only [div_eq_mul_inv]
  refine CvJet.neg ?_
  refine CvJet.clm ?_ Mat.mmCLM
  refine CvJet.pi fun k => CvJet.pi fun j => CvJet.sum _ fun i _ =>
    CvJet.mul (CvJet.sum _ fun l _ => ?_) (v.apply i)
  exact (((a.apply k).apply l).mul (((b i j l).add (b j i l)).sub (b l i j))).mul
    (CvJet.const cv_const)

-- end internal

/-- Apply ODE jet convergence to both rays and transported quantities (both limited by
losing one metric derivative). -/
lemma flowCv_along (hf : Ev (Flows G μ s t z)) (hf₀ : Flows G₀ μ₀ s₀ t₀ z₀)
    (hs : Cv s s₀) (ht : Cv t t₀)
    (h : ∀ (u : ℋ ℝ), Ev (u ∈ uIcc s t) → ∀ u₀ ∈ uIcc s₀ t₀, Cv u u₀ →
      let y : ℋ (Phase n) := flow G μ s u z
      let y₀ := flow G₀ μ₀ s₀ u₀ z₀
      Cv y y₀ ∧
        CvJet (k+1) G (event u y) G₀ (event u₀ y₀) ∧
        CvJet (k+1) μ (event u y) μ₀ (event u₀ y₀)) :
    FlowCv k G μ s t z G₀ μ₀ s₀ t₀ z₀ := /-impl-/ by
  have hz := (h s (.all left_mem_uIcc) _ left_mem_uIcc hs).1
  simp only [flow_self] at hz
  obtain ⟨f, p⟩ := Ode.cvJet_advect (k := k)
    (A := Function.curry (transportOp G μ)) (B := Function.curry (transportOp G₀ μ₀))
    (hf.mono fun h => h.ode) hf₀.ode hs ht (by
      intro u hu u₀ hu₀ cu
      obtain ⟨cy, cg, cm⟩ := h u hu u₀ hu₀ cu
      have good := (hf₀.mono hu₀).good
      have c := cvJet_rhs (by evt [hf, hu] with f h; exact (f.mono h).good)
        good cy.snd_nhds cg cm
      exact ⟨cy, c, cvJet_transportOp good c cg⟩)
  refine ⟨hf, hf₀, hz, f, ?_⟩
  refine (p.eval (CvJet.const (cv_const (a := Mat.one _)))).congr ?_ ?_
  · evt [hf] with hf
    exact hf.eventually.mono fun _ h => h.transport_prop
  · exact hf₀.eventually.mono fun _ h => h.transport_prop

/-! ## Strip limit argument -/

-- begin internal

open FloatPath
private lemma time_point (hs : Cv s s₀) (ht : Cv t t₀) {u} (hu : u ∈ uIcc s₀ t₀) :
    ∃ v : ℋ ℝ, Ev (v ∈ uIcc s t) ∧ Cv v u := by
  simpa only [sub_zero] using (Window.noOffset hs ht).pull hu

private structure Matches (k : ℕ∞)
    (G : ℋ (X (n+1) → Mat (n+1))) (μ : ℋ (X (n+1) → ℝ))
    (u : ℋ ℝ) (y : ℋ (Phase n))
    (G₀ : X (n+1) → Mat (n+1)) (μ₀ : X (n+1) → ℝ)
    (v : ℝ) (x : Phase n) : Prop where
  cv : Cv y x
  seq : Ev (Good G μ u y)
  lim : Good G₀ μ₀ v x
  metric : CvJet (k+1) G (event u y) G₀ (event v x)
  mass : CvJet (k+1) μ (event u y) μ₀ (event v x)

private lemma Matches.rhs (h : Matches k G μ t z G₀ μ₀ t₀ z₀) :
    Cv (rhs G μ t z) (rhs G₀ μ₀ t₀ z₀) :=
  (cvJet_rhs h.seq h.lim h.cv.snd_nhds h.metric h.mass).val

private lemma strip (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀)
    (hf : Ev (Ode.Flows (rhs G μ) s t z))
    (h : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ∀ v ∈ uIcc s₀ t₀, Cv u v →
      ∃ x, Matches k G μ u (flow G μ s u z) G₀ μ₀ v x) :
    FlowCv k G μ s t z G₀ μ₀ s₀ t₀ z₀ ∧
    ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ∀ v ∈ uIcc s₀ t₀, Cv u v →
      Cv (flow G μ s u z) (flow G₀ μ₀ s₀ v z₀) := by
  let y : ℋ (ℝ → Phase n) := fun u => flow G μ s u z
  have hd : Ev (∀ u ∈ uIcc s t, HasDerivWithinAt y (rhs G μ u (y u)) (uIcc s t) u) := by
    evt [hf] with f; exact fun u hu => (f.sol _ hu).2
  have aux (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) :
      ∃ v x, Matches k G μ u (y u) G₀ μ₀ v x := by
    obtain ⟨v, hv, cu⟩ := exists_cv_uIcc hs ht hu
    exact ⟨v, h u hu v hv cu⟩
  have seq : Ev (Flows G μ s t z) := by
    refine Ev.exists_iff.mpr ⟨y, Ev.and ?_ (Ev.all fun {_} => flow_self)⟩
    have good : Ev (∀ u ∈ uIcc s t, Good G μ u (y u)) := by
      simp only [Ev.forall_iff, Ev.imp_iff]
      intro u hu
      obtain ⟨_, _, m⟩ := aux u hu
      exact m.seq
    evt [good, hd] with g d; exact ⟨g, d⟩
  -- Extract a limit curve.
  have window := Window.noOffset hs ht
  have floats : Ev (Floats (uIcc s t) y (fun u => rhs G μ u (y u)) 0) :=
    hd.mono fun h => .of_deriv h
  have rhs_cv (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) : ∃ v, Cv (rhs G μ u (y u)) v := by
    obtain ⟨_, _, m⟩ := aux u hu
    exact ⟨_, m.rhs⟩
  have init : Cv (y s) z₀ := by simpa only [y, flow_self] using hz
  obtain ⟨Y, hY⟩ := window.compact cv_const floats rhs_cv ⟨_, init⟩
  have matchY v (hv : v ∈ uIcc s₀ t₀) (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) (cu : Cv u v) :
      Matches k G μ u (y u) G₀ μ₀ v (Y v) := by
    obtain ⟨x, m⟩ := h u hu v hv cu
    rwa [tendsto_nhds_unique (hY hu hv (by simpa)) m.cv]
  have good v (hv : v ∈ uIcc s₀ t₀) : Good G₀ μ₀ v (Y v) := by
    obtain ⟨u, hu, cu⟩ := time_point hs ht hv
    exact (matchY v hv u hu cu).lim
  -- Now this limit function solves the limit equation.
  have sol : Sol G₀ μ₀ Y (uIcc s₀ t₀) := by
    refine ⟨good, fun v hv => window.deriv cv_const floats hY hv fun u hu cu => ?_⟩
    exact (matchY v hv u hu (by simpa using cu)).rhs
  have start : Y s₀ = z₀ :=
    tendsto_nhds_unique (hY (.all left_mem_uIcc) left_mem_uIcc window.a) init
  have eq v (hv : v ∈ uIcc s₀ t₀) : flow G₀ μ₀ s₀ v z₀ = Y v := by
    rw [←start]
    exact (sol.mono (uIcc_subset_uIcc left_mem_uIcc hv)).flow_eq
  refine ⟨flowCv_along seq ⟨Y, sol, start⟩ hs ht ?_, ?_⟩
  · intro u hu v hv cu; rw [eq v hv]
    have m := matchY v hv u hu cu
    exact ⟨m.cv, m.metric, m.mass⟩
  · intro u hu v hv cu; rw [eq v hv]; exact (matchY v hv u hu cu).cv

/-! ## Persistence by tube bootstrap -/

private lemma persist (hf₀ : Flows G₀ μ₀ s₀ t₀ z₀)
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀)
    (hp : ∀ v ∈ uIcc s₀ t₀, ∀ᶠ q in 𝓝 (v, flow G₀ μ₀ s₀ v z₀),
      ∀ (u : ℋ ℝ) (y : ℋ (Phase n)), Cv u q.1 → Cv y q.2 → Matches k G μ u y G₀ μ₀ q.1 q.2) :
    FlowCv k G μ s t z G₀ μ₀ s₀ t₀ z₀ := by
  let Y := fun v => flow G₀ μ₀ s₀ v z₀
  have cont v (hv : v ∈ uIcc s₀ t₀) : ContinuousAt Y v := (hf₀.mono hv).hasDerivAt.continuousAt
  -- Uniform tube radius around limiting run, by compactness in time.
  have hδ : ∀ᶠ w in 𝓝 (0 : Phase n), ∀ v ∈ uIcc s₀ t₀,
      ∀ (u : ℋ ℝ) (y : ℋ (Phase n)), Cv u v → Cv y (w+Y v) → Matches k G μ u y G₀ μ₀ v (w+Y v) := by
    apply eventually_uIcc continuousAt_const continuousAt_const
    intro v hv
    have c : ContinuousAt (fun q : Phase n × ℝ => (q.2, q.1 + Y q.2)) (0, v) :=
      continuousAt_snd.prodMk (continuousAt_fst.add
        ((cont v hv).comp (f := Prod.snd) (x := ((0 : Phase n), v)) continuousAt_snd))
    unfold ContinuousAt at c
    simp only [zero_add] at c
    exact c.eventually (hp _ hv)
  obtain ⟨δ, δpos, δsmall⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hδ
  have near (u : ℋ ℝ) (y : ℋ (Phase n)) (v) (hv : v ∈ uIcc s₀ t₀) (cu : Cv u v)
      (hy : Ev (‖y-Y u‖ ≤ δ)) : ∃ x, Matches k G μ u y G₀ μ₀ v x := by
    obtain ⟨w, hw, cw⟩ := exists_cv_mem (x := y-Y u) (isCompact_closedBall (0 : Phase n) δ)
      (by simpa [Metric.mem_closedBall] using hy)
    have a := cw.add (cu.post (cont _ hv))
    exact ⟨_, δsmall hw _ hv u y cu (by simpa using a)⟩
  -- As long as the perturbed run stays in the tube it must converge.
  have atTime (r : ℋ ℝ) (v) (hv : v ∈ uIcc s₀ t₀) (cr : Cv r v) (f : Ev (Ode.Flows (rhs G μ) s r z))
      (b : Ev (∀ u ∈ uIcc s r, ‖flow G μ s u z - Y u‖ ≤ δ)) :
      FlowCv k G μ s r z G₀ μ₀ s₀ v z₀ := by
    refine (strip hs cr hz f ?_).1
    intro u hu a ha cu
    refine near u _ a (uIcc_subset_uIcc left_mem_uIcc hv ha) cu ?_
    evt [hu, b] with hu b; exact b _ hu
  -- Hence no exit.
  suffices Ev (Ode.Flows (rhs G μ) s t z) ∧ Ev (∀ u ∈ uIcc s t, ‖flow G μ s u z - Y u‖ ≤ δ) from
    atTime t _ right_mem_uIcc ht this.1 this.2
  refine Ode.flows_tube (w := fun _ => δ) (z := Y) (by evt []; exact continuousOn_const) ?_ ?_ ?_ ?_
  · have e : Ev (∀ u ∈ uIcc s t, ContinuousAt Y u) := by
      simp only [Ev.forall_iff, Ev.imp_iff]
      intro u hu
      obtain ⟨v, hv, c⟩ := exists_cv_uIcc hs ht hu
      have e : ∀ᶠ r in 𝓝 v, Flows G₀ μ₀ s₀ r z₀ := isOpen_flows.mem_nhds (hf₀.mono hv)
      exact c.ev (p := fun r => ContinuousAt Y r) (e.mono fun _ h => h.hasDerivAt.continuousAt)
    evt [e] with e; exact fun u hu => (e u hu).continuousWithinAt
  · have a := (hz.sub (hs.post (cont _ left_mem_uIcc))).norm
    exact a.eventually (ge_mem_nhds (by simpa [Y] using δpos))
  · intro u hu y hy
    obtain ⟨v, hv, cu⟩ := exists_cv_uIcc hs ht hu
    obtain ⟨_, m⟩ := near u y v hv cu hy
    evt [m.seq] with m; exact m.regular
  · intro r hr f b
    obtain ⟨v, hv, cr⟩ := exists_cv_uIcc hs ht hr
    have cy : Cv (flow G μ s r z) (Y v) := (atTime r _ hv cr f b).flow.val
    exact (cy.sub (cr.post (cont _ hv))).norm.eventually (gt_mem_nhds (by simpa using δpos))

-- end internal

/-- Persistence when convergence of metric and mass jets holds in neighborhoods. -/
lemma flowCv_near (hf₀ : Flows G₀ μ₀ s₀ t₀ z₀)
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀)
    (h : ∀ u ∈ uIcc s₀ t₀, ∀ᶠ b in 𝓝 (event u (flow G₀ μ₀ s₀ u z₀)),
      ∀ x : ℋ (X (n+1)), Cv x b →
        Ev (TemporalAt 2 G x ∧ CAt 2 μ x) ∧
        CvJet (k+1) G x G₀ b ∧ CvJet (k+1) μ x μ₀ b) :
    FlowCv k G μ s t z G₀ μ₀ s₀ t₀ z₀ := /-impl-/ by
  apply persist hf₀ hs ht hz
  intro v hv
  have e := (event_reg v (flow G₀ μ₀ s₀ v z₀)).continuousAt.eventually (h v hv)
  filter_upwards [e, (hf₀.mono hv).good.eventually] with q h g
  intro u y cu cy
  obtain ⟨a, cG, cm⟩ := h _ (tendsto_event cu cy)
  refine ⟨cy, ?_, g, cG, cm⟩
  have rad := (radicand_reg g.metric.temporal _ _).continuousAt.tendsto.comp
    (cG.val.prodMk_nhds (cm.val.prodMk_nhds cy.snd_nhds))
  have r : Ev (0 < radicand (G (event u y)) (μ (event u y)) y.2) :=
    rad.eventually (lt_mem_nhds g.rad)
  evt [a, r] with a r; exact ⟨a.1, a.2, r⟩

/-! ## Null runs -/

lemma FlowCv.dflow (h : FlowCv k G 0 s t z G₀ 0 s₀ t₀ z₀) :
    CvJet k (fun q => Ray.dflow G q.1 q.2.1 q.2.2) (s, t, z)
      (fun q => Ray.dflow G₀ q.1 q.2.1 q.2.2) (s₀, t₀, z₀) := /-impl-/ by
  exact h.flow.smooth ((dir_reg h.lim.good.snd_ne).lower le_top)

lemma FlowCv.factor (h : FlowCv k G 0 s t z G₀ 0 s₀ t₀ z₀) :
    CvJet k (fun q => Ray.factor G q.1 q.2.1 q.2.2) (s, t, z)
      (fun q => Ray.factor G₀ q.1 q.2.1 q.2.2) (s₀, t₀, z₀) := /-impl-/ by
  let L : ℝ × ℝ × Phase n →L[ℝ] Phase n := (snd ..).comp (snd ..)
  have a := h.flow.smooth ((freq_reg h.lim.good.snd_ne).lower le_top)
  have b := CvJet.preClm (x := (s, t, z)) (x₀ := (s₀, t₀, z₀)) L
    (CvJet.fixed ((freq_reg h.lim.start.snd_ne).lower (show k ≤ _ from le_top)) h.initial)
  have c := (a.prodMk b).smooth (g₀ := fun q => q.1 / q.2)
    (contDiffAt_fst.div contDiffAt_snd h.lim.freq_start.ne')
  exact c

-- begin internal

private lemma Matches.rate (h : Matches k G 0 t z G₀ 0 t₀ z₀) :
    Cv (rate G t z) (rate G₀ t₀ z₀) := by
  unfold Ray.rate
  have a := ((contDiff_dot (n := 0)).continuous.tendsto _).comp
    (h.cv.snd_nhds.prodMk_nhds h.rhs.snd_nhds)
  exact a.div
    ((h.cv.post (freq_reg h.lim.snd_ne).continuousAt).pow 2)
    (pow_ne_zero _ (freq_pos.mpr h.lim.snd_ne).ne')

private lemma dir_match (hg : Ev (Good G 0 t z)) (hu : Ev (freq z = 1))
    (ct : Cv t t₀) {b : X (n+1)} (cx : Cv (event t z) b) (h₀ : TemporalAt 2 G₀ b)
    (j : CvJet (k+1) G (event t z) G₀ b) :
    ∃ w, Matches k G 0 t z G₀ 0 t₀ w := by
  obtain ⟨p, hp, cp⟩ := exists_cv_mem (x := z.2) (isCompact_shell n) hu
  have ca : Cv z.1 b.tail := by
    simpa [event] using cx.post X.continuous_tail.continuousAt
  have cz : Cv z (b.tail, p) := ca.prodMk_nhds cp
  have pn := ne_zero_of_mem_shell hp
  rw [←tendsto_nhds_unique (tendsto_event ct cz) cx] at h₀ j
  exact ⟨_, cz, hg, good_null.mpr ⟨h₀, pn⟩, j, CvJet.const cv_const⟩

-- end internal

/-- Null runs whose positions have limits. No convergence assumption off path. -/
lemma flowCv_segment {D : Set (X (n+1))}
    (hf : Ev (Flows G 0 s t z))
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (h : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) →
      let x : ℋ (X (n+1)) := event u (flow G 0 s u z)
      ∃ b ∈ D, Cv x b ∧ TemporalAt 2 G₀ b ∧ CvJet (k+1) G x G₀ b) :
    Segment G₀ s₀ t₀ z₀ D ∧ FlowCv k G 0 s t z G₀ 0 s₀ t₀ z₀ := /-impl-/ by
  -- Obtain matches of directions by compactness.
  have a (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) (v) (cu : Cv u v) :
      ∃ w, Matches k G 0 u (dflow G s u z) G₀ 0 v w := by
    obtain ⟨b, _, cx, h₀, j⟩ := h u hu
    refine dir_match ?_ ?_ cu cx h₀ j
    · evt [hf, hu] with f hu; exact (f.mono hu).dgood
    · evt [hf, hu] with f hu; exact (f.mono hu).freq_dflow
  let y : ℋ (ℝ → ℝ) := fun u => Real.log (factor G s u z)
  let d : ℋ (ℝ → ℝ) := fun u => rate G u (dflow G s u z)
  -- Log frequency stays bounded by controlling its derivative via the directions.
  have floats : Ev (Floats (uIcc s t) y d 0) := by
    evt [hf] with f
    exact .of_deriv fun u hu => (f.mono hu).deriv_logFactor.hasDerivWithinAt
  have rate_cv (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) : ∃ r, Cv (d u) r := by
    obtain ⟨v, _, cu⟩ := exists_cv_uIcc hs ht hu
    obtain ⟨_, m⟩ := a u hu v cu
    exact ⟨_, m.rate⟩
  have init : Cv (y s) 0 := by
    apply cv_const.congr_ev
    evt [hf] with f; simp [y, factor_self f.start.snd_ne]
  obtain ⟨Y, hY⟩ := (Window.noOffset hs ht).compact cv_const floats rate_cv ⟨_, init⟩
  have full (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) (v) (hv : v ∈ uIcc s₀ t₀) (cu : Cv u v) :
      ∃ w, Matches k G 0 u (flow G 0 s u z) G₀ 0 v w := by
    have cl := hY hu hv (by simpa)
    obtain ⟨w, m⟩ := a u hu v cu
    -- Reconstruct phase, still on the good branch.
    have cp := (cl.post Real.continuous_exp.continuousAt).mul (hz.post (freq_reg hn).continuousAt)
    refine ⟨_, ?_, ?_, m.lim.to_dil (mul_pos (Real.exp_pos (Y v)) (freq_pos.mpr hn)), m.metric, m.mass⟩
    · refine Cv.congr_ev (Cv.post (cp.prodMk_nhds m.cv) (dil_reg _ _).continuousAt) ?_
      evt [hf, hu] with f hu
      dsimp [uncurry, y]; rw [Real.exp_log (f.mono hu).factor_pos]
      exact (f.mono hu).flow_eq_dil.symm
    · evt [hf, hu] with f hu; exact (f.mono hu).good
  obtain ⟨fc, c⟩ := strip hs ht hz (by evt [hf] with f; exact f.ode) full
  refine ⟨⟨fc.lim, ?_⟩, fc⟩
  intro v hv
  obtain ⟨u, hu, cu⟩ := time_point hs ht hv
  obtain ⟨_, d, e, _⟩ := h u hu
  rwa [tendsto_nhds_unique (tendsto_event cu (c u hu v hv cu)) e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
