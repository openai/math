module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform

/-!
# Transmission and the studio offer desk

For `Mill` we need estimates on the bids sent to planning: they have
sensible size and vary slowly with trial inputs. Since a bid reads a
transmission leg using the smoothed global host, we have to:

1. have a tool to compare rays in different metrics (`flow_diff`,
   Duhamel, working about a standard limiting ray);
2. check metric hypotheses — compactness, station comparison and
   smoothability estimates (`Mellow`, `Seat.frosted`);
3. estimate leg data in a bid; get size and change (`Desk.basic`,
   `Desk.diff`; we can move to a limiting leg by stride compactness).

The second part also prepares compactness and smoothing estimates
for the actual output checks (`View` etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW

open ER Wedge Transmit Function Filter Topology
open scoped Accelerate FastAdditive

/-! ## Ray transport -/

section Transport

open Ray

variable {G G' : ℋ (X 4 → Mat 4)} {G₀ : X 4 → Mat 4}
  {s t : ℋ ℝ} {s₀ t₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}
  {p : Gauge} {d : ℋ ℝ}

private theorem map_cv (h : MetricCv G G₀) (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀)
    (hf : Flows G₀ 0 s₀ t₀ z₀) : FlowCv 1 G 0 s t z G₀ 0 s₀ t₀ z₀ := by
  apply flowCv_near hf hs ht hz
  intro u _
  exact Eventually.of_forall fun b x hx => ⟨by
    evt [h.regular] with hr
    exact ⟨(hr.choose_spec x).1, contDiffAt_const⟩,
    (h.cv hx).lower (by decide), .fixed contDiffAt_const hx⟩

/-- Difference of vector fields at a common state with good limit. -/
private theorem rhs_diff (h : MetricCv G G₀) (h' : MetricCv G' G₀)
    (hs : Cv s s₀) (hz : Cv z z₀)
    (hd : ∀ x : ℋ (X 4), p.Sym 1 (G-G') x (fun _ => 1) d)
    (ok : Ev (Good G 0 s z)) (ok' : Ev (Good G' 0 s z)) (ok₀ : Good G₀ 0 s₀ z₀) :
    p.Dom (rhs G 0 s z - rhs G' 0 s z) d := by
  have e : Cv (event s z) (event s₀ z₀) :=
    Cv.post (hs.prodMk_nhds hz) (f := uncurry event) (by unfold uncurry Ray.event; fun_prop)
  evrw [ok.mono Ray.Good.rhs_eq, ok'.mono Ray.Good.rhs_eq]
  simp only [Pi.zero_apply, fderiv_zero]
  have ed : p.Dom (fderiv ℝ G (event s z) - fderiv ℝ G' (event s z)) d := by
    refine ((hd (event s z)).drift.d1_one le_rfl).congr ?_
    evt [ok, ok'] with a b
    exact fderiv_sub (a.metric.smooth.differentiableAt (by decide))
      (b.metric.smooth.differentiableAt (by decide))
  have args {F : ℋ (X 4 → Mat 4)} (m : MetricCv F G₀) :=
    (m.cv e).val.prodMk_nhds ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
      ((hz.post continuousAt_snd).prodMk_nhds (((m.cv e).fderiv_cv (by decide)).prodMk_nhds
        (tendsto_const_nhds (x := (0 : X 4 →L[ℝ] ℝ))))))
  have lip := Gauge.Dom.post_cv (G := p) (r := d) ?_
    ((rhsJet_reg ok₀.metric.eventually_temporal.self_of_nhds ok₀.rad _ 0).lower le_top)
    (args h) (args h')
  · exact lip
  · simp only [Prod.mk_sub_mk, sub_self]
    exact (hd (event s z)).val.prodMk (.prodMk .zero (.prodMk .zero (ed.prodMk .zero)))

/-- Switching from one flow to the other at a variable time. -/
private theorem carry_deriv {G G' : X 4 → Mat 4} {s t u : ℝ} {z : Phase 3}
    (h : Flows G 0 s u z) (h' : Flows G' 0 u t (flow G 0 s u z)) :
    let w := flow G 0 s u z
    HasDerivAt (fun r => flow G' 0 r t (flow G 0 s r z))
      (fderiv ℝ (fun q => flow G' 0 q.1 q.2.1 q.2.2) (u, t, w)
        (0, 0, rhs G 0 u w - rhs G' 0 u w)) u := by
  intro w
  have c : HasDerivAt (fun r => (r, t, flow G 0 s r z)) (1, 0, rhs G 0 u w) u :=
    (hasDerivAt_id u).prodMk ((hasDerivAt_const u t).prodMk h.hasDerivAt)
  have a := h'.reg.differentiableAt (by simp)
  have b := a.hasFDerivAt.comp_hasDerivAt u c
  rw [h'.fderiv_all] at b ⊢
  simpa using! b

/-- If metrics change little, so do ray legs. We have ordinary low convergence
(so flows in the proof are defined, with bounded derivative); `carry_deriv`
and MVT capture the actual rate `d` (possibly in a coarser gauge). -/
theorem flow_diff (h : MetricCv G G₀) (h' : MetricCv G' G₀)
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀) (h₀ : z₀.2 ≠ 0)
    (hd : ∀ x : ℋ (X 4), p.Sym 1 (G-G') x (fun _ => 1) d) :
    p.Dom (flow G 0 s t z - flow G' 0 s t z) d := by
  let f : ℋ (ℝ → Phase 3) := fun u => flow G' 0 u t (flow G 0 s u z)
  suffices p.Dom (f t - f s) d by simpa [f]
  apply Gauge.dom_segment'
  intro u hu
  have eu : ordinary.Dom u 1 := by
    simpa using (hs.dom.sub .zero).on_segment (ht.dom.sub .zero) hu
  obtain ⟨v, cv⟩ := eu.exists_cv
  have h1 := map_cv h hs cv hz (h.limit.choose_spec.flows _ _ h₀)
  have h2 := map_cv h' cv ht h1.flow.val
    (h1.lim.change (h.limit.choose_spec.flows _ _ h₀))
  have dx := rhs_diff h h' cv h1.flow.val hd (h1.seq.mono Flows.good)
    (h2.seq.mono Flows.start) h1.lim.good
  have de := (h2.flow.fderiv_cv le_rfl).dom.of_ordinary.eval
    (.prodMk .zero (.prodMk .zero dx))
  let f' : ℋ (Phase 3) := deriv f u
  have de' : p.Dom f' d := by
    simp only [one_mul] at de
    refine de.congr ?_
    evt [h1.seq, h2.seq] with a b
    exact (carry_deriv a b).deriv.symm
  refine ⟨?_, ?_⟩
  · evt [h1.seq, h2.seq] with a b
    exact (carry_deriv a b).differentiableAt
  · simpa only [f', ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one, one_mul] using
      (ht.dom.sub hs.dom).of_ordinary.smul de'

end Transport

/-! ## Evaporating errors and smoothing -/

variable [Epoch]

/-- Smooth *and narrow cones*. Here we only need regularity and error, not cone comparison. -/
theorem dry_narrow_aux {k : ℕ∞} {g : ℋ TenF} {x : ℋ (X 4)}
    (h : ∀ y : ℋ (X 4), K.Negl (y-x) → ∃ r : ℋ ℝ,
      K.Modt r ∧ K.g.Sym (k+1) g y (fun _ => r) 1) :
    Ev (CAt ⊤ (narrow g) x) ∧ Evap k (narrow g - g) x :=
  Evap.dry_smooth h narrow_smooth narrow_negl

theorem dry_narrow {r : ℋ ℝ} {k : ℕ∞} {g : ℋ TenF} {x : ℋ (X 4)}
    (hr : K.Modt r)
    (h : ∀ y : ℋ (X 4), K.Negl (y-x) → K.g.Sym (k+1) g y (fun _ => r) 1) :
    Ev (CAt ⊤ (narrow g) x) ∧ Evap k (narrow g - g) x :=
  dry_narrow_aux (fun y hy => ⟨_, hr, h y hy⟩)

/-! ## Comparing metrics, and the lift -/

section Weather

variable [Climate]
variable {G : ℋ TenF}

def Glass : Set (Ten ℝ) := {u | Temporal (unpack u)}

omit [Epoch] [Climate] in
theorem glass_open : IsOpen Glass :=
  isOpen_iff_mem_nhds.mpr fun _ (h : Temporal _) =>
    (continuous_unpack.continuousAt.eventually h.eventually).mono (fun _ e => e (unpack_symm _))

theorem wide_glass (x : ℋ (X 4)) : ordinary.Safe Glass (pack (stationI x)) :=
  (StationBounds.wide_safe .inner x).map continuous_pack.continuousOn (by
    intro g (hg : Temporal g)
    show Temporal (unpack (pack g))
    rwa [unpack_pack_eq hg.lorentz.symm])

theorem wide_tensor : Ev (tensor (pack ∘ stationI) = stationI) := by
  refine (Ev.forall_iff.mpr ?_).mono fun e => funext e
  intro x
  evt [(StationBounds.wide_safe .inner x).mem] with h
  exact unpack_pack_eq (show Temporal _ from h).lorentz.symm

/-- Value closeness to wide metric. Gives compact containment for temporal condition. -/
structure Tempered (G : ℋ TenF) : Prop where
  value (x : ℋ (X 4)) : K.g.Dom (G x - pack (stationI x)) (ε 0.5)

theorem Tempered.glass (h : Tempered G) (x : ℋ (X 4)) : ordinary.Safe Glass (G x) :=
  (wide_glass x).perturb glass_open (by
    have e := h.value x
    unfold ε at e
    simp only [dist_eq_norm]; dominance only [e])

theorem Tempered.safe (h : Tempered G) (x : ℋ (X 4)) :
    ordinary.Safe {g | Temporal g} (tensor G x) :=
  (h.glass x).map continuous_unpack.continuousOn (fun _ hg => hg)

theorem Tempered.size (h : Tempered G) (x : ℋ (X 4)) :
    ordinary.Dom (temporalSize (tensor G x)) 1 := (h.safe x).dom_of_continuousOn
      (fun _ hg => (Temporal.temporalSize_cont hg).continuousWithinAt)

omit [Epoch] [Climate] in
theorem standard_bound {f : ℋ (X 4 → ℝ)}
    (h : ∀ x : ℋ (X 4), ordinary.Dom (f x) 1) :
    ∃ C : ℝ, Ev (∀ x, f x ≤ C) := by
  obtain ⟨C, -, e⟩ :=
    Gauge.Dom.uniform_ordinary_one (p := fun _ => True) (x := f) (fun x _ => h x)
  exact ⟨C, e.mono fun b x => (le_abs_self _).trans (b x trivial)⟩

theorem Tempered.compact (h : Tempered G) :
    ∃ C : ℝ, Ev (∀ x, temporalSize (tensor G x) ≤ C) := standard_bound (fun x => h.size x)

theorem Tempered.bounds (h : Tempered G) {p : Gauge} {r : ℋ ℝ} (hr : p.Dom (1 : ℋ ℝ) r)
    (x : ℋ (X 4)) (hg : p.Sym 2 G x (fun _ => r) 1) :
    Ev (TemporalAt 2 (tensor G) x) ∧ p.Dom (Ray.size (tensor G) x) (r ^ 2) := by
  have a : p.Sym 2 (tensor G) x (fun _ => r) 1 := hg.clm unpackCLM
  refine ⟨?_, ?_⟩
  · evt [a.uc.ev_nat, (h.safe x).mem] with ha ht
    exact .of_symm ha ht (Eventually.of_forall (tensor_symm G))
  · unfold Ray.size
    have base : p.Dom (temporalSize (tensor G x)) (r ^ 2) :=
      (h.size x).of_ordinary.trans (by dominance only [hr])
    -- Two steps also avoids a high-cost defeq through nested fderiv.
    have der := a.drift.fderiv_iso (l := 1) le_rfl
    have one := der.val.norm.trans (b := r^2) (by dominance only [hr])
    have two := (der.drift.d1 le_rfl).norm.trans (b := r^2) (by dominance only)
    exact (base.add one).add two

theorem Tempered.u_reg (h : Tempered G)
    (hg : ∀ x : ℋ (X 4), K.g.Sym 2 G x (fun _ => H.val ^ 4) 1) :
    Ev (Ray.Regular (tensor G) (H.val ^ 10)) := by
  refine Ev.forall_iff.mpr ?_
  intro x
  obtain ⟨a, b⟩ := h.bounds (by dominance only) x (hg x)
  exact a.and (by dominance only [b])

theorem Tempered.host_reg (h : Tempered G)
    (hg : ∀ x : ℋ (X 4), ordinary.Sym 2 G x (fun _ => 1) 1) :
    ∃ C : ℝ, Ev (Ray.Regular (tensor G) C) := by
  have H (x : ℋ (X 4)) := h.bounds .refl x (hg x)
  obtain ⟨C, c⟩ := standard_bound (f := Ray.size (tensor G)) (fun x => by simpa using (H x).2)
  exact ⟨C, Ev.forall_iff.mpr fun x => (H x).1.and (Ev.forall_iff.mp c x)⟩

variable [Ladder]

/-- Global low order closeness; enough to use the ray results. -/
structure Mellow (G : ℋ TenF) : Prop where
  close (x : ℋ (X 4)) :
    K.g.Sym kPage (G - pack ∘ stationI) x (fun _ => 1) (ε (0.60 - 0.002))

omit [Climate] in
theorem host_large : 100000 ≤ kHost := by unfold kHost; have := root_large; omega

omit [Climate] in
theorem host_page : kHost + 1000 ≤ kPage := by
  unfold kHost kPage kWide
  have := root_large
  omega

omit [Climate] in
theorem page_large : 100000 ≤ kPage := by have := host_large; have := host_page; omega

omit [Climate] in
theorem le_page {n : ℕ∞} (hn : n ≤ 100000) : n ≤ kPage :=
  hn.trans (by exact_mod_cast page_large)

omit [Climate] [Ladder] in
theorem Mellow.temp (h : Mellow G) : Tempered G :=
  ⟨fun x => (h.close x).val.trans (by unfold ε; dominance only)⟩

omit [Ladder] in
theorem Mellow.low (h : Mellow G) (x : ℋ (X 4)) :
    ordinary.Sym kPage G x (fun _ => 1) 1 :=
  via_close (h.close x) ((wide_packed x).lower (by exact_mod_cast page_le))

theorem Mellow.reg (h : Mellow G) :
    ∃ C : ℝ, Ev (Ray.Regular (tensor G) C) :=
  h.temp.host_reg (fun x => (h.low x).lower (le_page (by decide)))

omit [Ladder] in
theorem Mellow.wide (h : Mellow G) (x : ℋ (X 4)) :
    K.g.Sym kPage (tensor G - stationI) x (fun _ => 1) (ε (0.60 - 0.002)) := by
  evrw [← wide_tensor]
  simp_rw [← tensor_sub]
  exact (h.close x).clm unpackCLM

omit [Ladder] in
theorem Mellow.tube (h : Mellow G) (x : ℋ (X 4)) (m : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym kPage (G - station.g .inner) x (fun _ => 1) (ε (0.60 - 0.002)) := by
  have base := (StationBounds.g .inner x m).lower
    (WithTop.coe_le_coe.mpr (page_le.trans wide_pose))
  apply (h.close x).via_thick ((h.low x).sub base).uc
    (m.mono fun hy => Cyl.tube_thick zero_lt_one hy)
  evt [wide_agree] with e
  refine Eventually.of_forall fun y my => ?_
  change _ - pack (stationI y) = _
  rw [e my]
  exact congrArg _ (pack_unpack _)

theorem Mellow.metric (h : Mellow G) (met : MetricCv stationI flatI) :
    MetricCv (tensor G) flatI := by
  obtain ⟨C, hC⟩ := h.reg
  refine ⟨hC.mono (fun c => ⟨C, c⟩), met.limit, ?_⟩
  intro x y a
  have d := (h.wide x).lower (le_page (n := 3) (by decide))
  exact (met.cv a).perturb_scale d (by unfold ε; dominance only)

variable {S : Spool} {x y : ℋ Sample} {z : ℋ (X 4)} {b : ℝ}

/-- Smoothed ambient extension, as used to plan a bid. -/
def glazed [Cur] (x : Draft) : TenF := narrow (globalHost x)

theorem Seat.mellow (h : Seat S x) : Mellow (globalHost x.1) := ⟨h.low_close⟩

/-- Smoothness, with evaporating error at low order. -/
theorem Seat.glaze (h : Seat S x) (z : ℋ (X 4)) :
    Ev (CAt ⊤ (glazed x.1) z) ∧ Evap kPage (glazed x.1 - globalHost x.1) z :=
  dry_narrow (r := 1) (by dominance only) fun y _ => by
    rw [← Nat.cast_add_one, page_wide]
    exact (h.low_global y).of_ordinary

/-- Low comparison survives smoothing. -/
theorem Seat.frosted (h : Seat S x) : Mellow (glazed x.1) := by
  refine ⟨fun z => ?_⟩
  apply Evap.via _ (h.mellow.close z) .refl (by unfold ε; dominance only)
  simpa using (h.glaze z).2

/-- In sky even the full smoothing error jet is negligible (each finite order). -/
theorem Seat.frost (h : Seat S x) (hz : Sky z) :
    Evap ⊤ (glazed x.1 - globalHost x.1) z := by
  have hm : K.Modt S.R := by dominance only [h.modest.hi]
  refine (dry_narrow hm ?_).2
  intro y hy
  simpa using h.high_global (hz.near (y := y) (by unfold Fleck; dominance only [hy]))

theorem Passage.glaze (h : Passage S b x y) (z : ℋ (X 4)) :
    K.g.Sym kPage (glazed y.1 - glazed x.1) z (fun _ => 1) (ε (b - 0.002)) :=
  Evap.via (by
      convert (h.seat'.glaze z).2.sub (h.seat.glaze z).2 using 1
      funext i; exact sub_sub_sub_comm ..)
    (h.low_global z) .refl (by unfold ε; dominance only)

open Stitch

/-- Button for the lift: regular data sampled on axis. -/
def button [Cur] (x : Draft) (t : ℝ) : Dot :=
  (x.rem (X.cons t Cyl.focus), x.slots t)

omit [Ladder] in
theorem Base.axis (h : Base S x) (t : ℋ ℝ) :
    Ev (X.cons t Cyl.focus ∈ S.slow.under) :=
  (h.ok.good Climate.rim).under_axis.mono (fun f => f t)

omit [Ladder] in
theorem Seat.first (h : Seat S x) (t : ℋ ℝ) :
    Ev ((button x.1 t).1 = x.2 (X.cons t Cyl.focus)) := by
  evt [h.tiny.rem.agrees, h.axis t] with agree m
  exact agree m

/-- The same value read as the regular part in Eulerian coordinates. -/
theorem Seat.on_axis (h : Seat S x) (t : ℋ ℝ) :
    Ev ((button x.1 t).1 = x.2 (x.1.back (x.1.chart (X.cons t Cyl.focus)))) := by
  evt [h.first t, h.clear.left] with e a
  exact e.trans (congrArg x.2 (a _)).symm

/-- Validity of buttons even in the limit (temporal metric, valid pose). -/
theorem Seat.button_safe (h : Seat S x) (t : ℋ ℝ) :
    ordinary.Safe {d : Dot | d.Solid} (button x.1 t) := by
  have m : ordinary.Safe Glass (button x.1 t).1 := by
    apply (h.mellow.temp.glass (x.1.chart (X.cons t Cyl.focus))).congr
    evt [h.under (h.axis_mem t), h.on_axis t] with p e
    exact p.value.trans e.symm
  exact m.prod (h.slots_safe t)

def ButtonOK := ∀ d : Dot, d.Solid → CAt ⊤ Dot.lift d

theorem Seat.float (h : Seat S x) (ok : ButtonOK) (l : ℋ Kit.Lens) :
    ordinary.Dom (lift x.1 l) 1 :=
  (h.button_safe ((album l).s.lo + l.t)).dom_of_continuousOn
    (fun _ m => (ok _ m).continuousAt.continuousWithinAt)

/-- Lift changes are small, by comparing regular parts and slots. -/
theorem Passage.float (h : Passage S b x y) (ok : ButtonOK) (l : ℋ Kit.Lens) :
    K.g.Dom (lift y.1 l - lift x.1 l) (ε (b - 0.02)) := by
  let t : ℋ ℝ := (album l).s.lo + l.t
  obtain ⟨d, m, c⟩ := (h.seat.button_safe t).exists_cv
  have diff : K.g.Dom (button y.1 t - button x.1 t) (ε (b - 0.02)) := by
    suffices K.g.Dom ((button y.1 t).1 - (button x.1 t).1) (ε (b - 0.02)) from
      this.prodMk ((h.slots t).val.trans (by unfold ε; dominance only))
    evrw [h.seat'.first t, h.seat.first t]
    exact (h.low_part ((h.left.axis t).mono fun a => a.1)).val.trans (by unfold ε; dominance only)
  have cv : Cv (button y.1 t - button x.1 t) 0 := by
    rw [cv_zero_iff]
    unfold ε at diff
    dominance only [diff, h.short]
  exact diff.post_cv ((ok _ m).lower le_top) (by simpa using cv.add c) c

end Weather

/-! ## Bids -/

abbrev spoke [Cur] (i : Kit.Lens) (k : Knob) :=
  (txWire k.1 i.track).leg i.index

abbrev wireGlass [Cur] (x : Draft) := tensor (glazed x)

theorem shifted {G : X 4 → Mat 4} (hg : Cyl.Periodic G Δ) (l : Leg) (j : ℤ) :
    (l.shift (mark j)).before G = l.before G :=
  congrFun (Ray.flow_periodic (hg.int_mul j) l.start l.t) _

theorem before_shift [Cur] (i : Kit.Lens) (k : Knob) (G : X 4 → Mat 4)
    (hg : Cyl.Periodic G Δ) (j : ℤ) :
    (i.txLeg k.1).before G = ((spoke i k).shift (mark j)).before G :=
  (shifted hg (spoke i k) i.epoch).trans (shifted hg _ j).symm

theorem GoodKnob.fst {k : ℋ Knob} (hk : GoodKnob k) : Ev (‖k.1‖ ≤ 1) :=
  hk.mono fun h => (norm_fst_le _).trans h

/-- Valid on the icon and label tests with given transmission knob. -/
def posted (i : ℋ Kit.Lens) (k : ℋ Knob) (b : ℋ Bid) :=
  K.g.Dom (b - i.bid k.1 ((i.txLeg k.1).before stationI) b.2.2) (shutter ^ 10)

theorem posted.proper {i : ℋ Kit.Lens} {k : ℋ Knob} {b : ℋ Bid}
    (h : posted i k b) (hk : GoodKnob k) : ProperBid i b := ⟨k.1, hk.fst, h⟩

omit [Epoch] in
private theorem self_offset {F : Type} [NormedAddCommGroup F] {x : ℋ F} {s : ℋ ℝ} :
    K.g.Dom (x - x) s :=
  Gauge.Dom.zero.congr (.all (sub_self _).symm)

theorem posted.perturb {i : ℋ Kit.Lens} {k : ℋ Knob} {u v : ℋ Bid} (hp : posted i k u)
    (hd : K.g.Dom (v-u) (shutter ^ 10)) : posted i k v := by
  have h : K.g.Dom (v - i.bid k.1 ((i.txLeg k.1).before stationI) u.2.2) (shutter ^ 10) :=
    (hd.add hp).congr (.all (sub_add_sub_cancel ..))
  exact h.fst.prodMk (h.snd.fst.prodMk self_offset)

/-- The inputs in a difference estimate for coupling. Will bid at both ends. -/
structure CoupleCase (b : ℝ) (k l : ℋ Knob) (x y : ℋ Sample) : Prop
    extends Passage spool b x y where
  per : Ev x.1.Periodic
  per' : Ev y.1.Periodic
  leftKnob : GoodKnob k
  rightKnob : GoodKnob l
  negl : K.Negl (k-l)

variable [Climate] [Ladder]
variable {S : Spool} {x y : ℋ Sample}

omit [Ladder] in
theorem Seat.wire (h : Seat S x) (hx : Ev x.1.Periodic) :
    Ev (Cyl.Periodic (wireGlass x.1) Δ) := by
  evt [h.per, hx] with p hx
  exact (narrow_periodic (p hx)).comp unpack

/-- Hypotheses at the offer desk. -/
structure Desk : Prop where
  buttons : ButtonOK
  tx : TxTrials
  planner : Plannable
  met : MetricCv stationI flatI

namespace Desk

variable {k l : ℋ Knob} {i : ℋ Kit.Lens} (g : Desk)
include g

omit [Climate] [Ladder] in
theorem stride (hk : GoodKnob k) (hi : Ev i.Ok) :
    ∃ (j : ℋ ℤ) (o : Leg), Leg.Converges ((spoke i k).shift (mark j)) o ∧ o.Live flatI := by
  let := g.tx
  have tr := TxTrials.trial hk.fst (hi.mono (fun a => a.1))
  have e : Ev (i.index < (txWire k.1 i.track).n) := by
    evrw [tr.n]
    exact hi.mono (fun a => a.2)
  obtain ⟨j, o, h, m⟩ := tr.stride.compact e
  exact ⟨j, o, h, ⟨m.toFits, m.incoming⟩⟩

omit [Climate] [Ladder] in
/-- Changing the metric. Can shift to get a convergent leg. -/
theorem bend (hk : GoodKnob k) (hi : Ev i.Ok) {G G' : ℋ (X 4 → Mat 4)} {d : ℋ ℝ}
    (h : MetricCv G flatI) (h' : MetricCv G' flatI)
    (p : Ev (Cyl.Periodic G Δ)) (p' : Ev (Cyl.Periodic G' Δ))
    (hd : ∀ x : ℋ (X 4), K.g.Sym 1 (G-G') x (fun _ => 1) d) :
    K.g.Dom ((i.txLeg k.1).before G - (i.txLeg k.1).before G') d := by
  obtain ⟨j, _, ho, m⟩ := g.stride hk hi
  evrw [p.mono (fun a => before_shift i k G a j), p'.mono (fun a => before_shift i k G' a j)]
  exact flow_diff h h' ho.start ho.t ho.z m.incoming.start.snd_ne hd

omit [Climate] [Ladder] in
/-- Changing the transmission knob. -/
theorem bend_tx (hk : GoodKnob k) (hl : GoodKnob l) (hi : Ev i.Ok)
    (hd : K.Negl (k.1-l.1))
    {G : ℋ (X 4 → Mat 4)} (h : MetricCv G flatI) (p : Ev (Cyl.Periodic G Δ)) :
    K.Negl ((i.txLeg k.1).before G - (i.txLeg l.1).before G) := by
  let := g.tx
  have e : K.Negl (txScale * ‖k.1 - l.1‖) := by unfold txScale; dominance only [hd]
  have s := TxTrials.stable hk.fst hl.fst (hi.mono (fun a => a.1)) (hi.mono (fun a => a.2))
  obtain ⟨j, _, ho, m⟩ := g.stride hk hi
  evrw [p.mono (fun a => before_shift i k G a j), p.mono (fun a => before_shift i l G a j)]
  have a := Leg.Stable.before ho h m (s.shift (mark j)) e.cv
  exact fun b => Scale.bd_iff_dom.mpr (a.of_ordinary.trans (Scale.bd_iff_dom.mp (e b)))

/-- Single bid: by comparison with metric `stationI` it passes the test
`posted`; icon and lift are bounded. -/
theorem basic (hk : GoodKnob k) (hi : Ev i.Ok)
    (h : Seat S x) (p : Ev x.1.Periodic) :
    posted i k (bid k x.1 i) ∧ K.g.Dom (bid k x.1 i).1 1 ∧ K.g.Dom (lift x.1 i) 1 := by
  have d := g.bend hk hi (h.frosted.metric g.met) g.met (h.wire p) wide_period
    (fun z => (h.frosted.wide z).lower (le_page (by decide)))
  have a : K.g.Dom ((bid k x.1 i).1 - icon (i.txLeg k.1) ((i.txLeg k.1).before stationI))
      (shutter ^ 10) := by
    refine (d.trans ?_).prodMk (self_offset (x := (bid k x.1 i).1.2))
    unfold ε shutter; dominance only
  refine ⟨?_, ?_, (h.float g.buttons i).of_ordinary⟩
  · exact a.prodMk (self_offset (x := (bid k x.1 i).2))
  · have b := g.planner.icon_size hi hk.fst
    simpa using! (a.trans (show K.g.Dom (shutter ^ 10) 1 by unfold shutter; dominance only)).add
      b.of_ordinary

variable {b : ℝ} (s : CoupleCase b k l x y)
include s

omit g [Climate] [Ladder] in
private theorem knob_rate (c : ℝ) : K.g.Dom ‖l.1-k.1‖ (ε c) := by
  unfold ε
  dominance only [show K.Negl (l.1-k.1) from s.negl.symm.fst]

omit [Climate] [Ladder] in
theorem label_rate (hi : Ev i.Ok) (c : ℝ) :
    K.g.Dom (bid l y.1 i - bid k x.1 i).2.1 (ε c) :=
  (g.planner.label_dist hi (s.rightKnob.fst.and s.leftKnob.fst)).of_ordinary.trans (knob_rate s c)

/-- Difference estimate on the entire bid. For `label` we even have a
negligible change (`label_rate`); the icon needs the leg calculation
here: change transmission knob and change metric. -/
theorem diff (hi : Ev i.Ok) :
    K.g.Dom (bid l y.1 i - bid k x.1 i) (ε (b-0.02)) := by
  have m := s.seat.frosted.metric g.met
  have w := s.seat.wire s.per
  have n : K.Negl (l.1-k.1) := s.negl.symm.fst
  have a := g.bend_tx s.rightKnob s.leftKnob hi n m w
  have d (z : ℋ (X 4)) : K.g.Sym 1 (wireGlass y.1 - wireGlass x.1) z (fun _ => 1) (ε (b-0.02)) := by
    simp only [wireGlass, ← tensor_sub]
    refine (((s.glaze z).lower ?_).mono ?_).clm unpackCLM
    · exact le_page (by decide)
    · unfold ε; dominance only
  have e := g.bend s.rightKnob hi (s.seat'.frosted.metric g.met) m (s.seat'.wire s.per') w d
  have t := g.planner.icon_dist s.rightKnob.fst s.leftKnob.fst hi
  refine Gauge.Dom.prodMk ?_ (.prodMk
    (g.label_rate s hi _) (s.float g.buttons i))
  refine Gauge.Dom.prodMk ?_ (t.snd.of_ordinary.trans (knob_rate s _))
  have a' : K.g.Dom ((i.txLeg l.1).before (tensor (glazed x.1)) -
      (i.txLeg k.1).before (tensor (glazed x.1))) (ε (b-0.02)) := by unfold ε; dominance only [a]
  simpa using! e.add a'

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
