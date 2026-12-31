module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage.Badge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

/-!
# Model below the barrier

Continuation of Badge and Radio. We want to simulate evolution as
observed **under** a low graph near the source where barriers offer
local protection. Cusp and oscillating corrections live on the other
side. Use replacements enjoying smooth convergence in a whole neighborhood
of the source (via regular-part splitting from the Tail theory), agreeing
with actual coefficients when read from below.

* Use these both for the displacement label and the model equation;
  for the latter invoke the mirror-extension construction. Also read
  the slot-drive coefficients (motor) this way, for smooth convergence
  in time. The limit equation genuinely reflects the original along the
  source, while coming from a steering model.
* `screen`: for any required duration, a convergent model family and
  such that (eventually) there is a comparison booth with a uniform
  window radius and step length. For one period we also record the
  connection with steering.

The namespace `Mirage` is used for the
model and limiting-obstruction subproofs at the source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage

set_option autoImplicit false

noncomputable section

open scoped Source.Config
open Set Filter Topology
open Aug ER Cyl Wedge Focus
open Source (Config)
open scoped Accelerate FastAdditive

variable {c : Config} {j : Job c} {v : j.Venue} {K : Scale} {p : ℋ (Play c)}

/-- Model for source exclusion over duration T. A, B are
the equation and its limit; σ, τ ditto for the displacement label.
`band` packages convergence for the track dynamics; `booths` is for
short-step comparison. The limit also has a periodic label; its equation
agrees along the source in a closure-of-interior sense (`glazed`). -/
public structure Screen (j : Job c) (p : ℋ (Play c)) (T : ℝ) where
  A : ℋ Eqn
  B : Eqn
  σ : ℋ (Label c)
  τ : Label c
  band : Band p j.base A B
  tag : Tagged τ
  shift : Periodic τ j.root.L
  label_cv {x : ℋ (X 4)} {y} : Cv x y → CvJet (↑(workHi c) + 1) σ x τ y
  r : ℝ
  d : ℝ
  step : 0 < d
  booths : Ev (Booth j p A σ T r d)
  glazed : Glazed j.base.alignedEqn B (fun _ => focus) T
  calibrated : T = j.root.L → Calibrated j.base B

/-! ## Smooth replacement in a window -/

/-- Replacement g agrees in jets below the barrier, with high regularity
in a tube around the source. g is in lab coordinates. -/
structure View (j : Job c) (r : ℝ) (q : Play c) (g : TenF) : Prop where
  met {x : X 4} : x.tail ∈ underLo j r → JEq (q.phi x) c.W g q.g
  reg {x : X 4} : dist x.tail focus < r → CAt (↑(workHi c) + 1 + 1) g (q.phi x)

/-- Replacements with smooth convergence on the tube. -/
structure Glimmer (j : Job c) (p : ℋ (Play c)) where
  r : ℝ
  g : ℋ TenF
  G : TenF
  room : Room j r
  views : Ev (View j r p g)
  limit : View j r j.base G
  periodic : Periodic G j.root.L
  cv {x : ℋ (X 4)} {y} : Cv x y → dist y.tail focus < r →
    CvJet ⊤ g (p.phi x) G (j.base.phi y)

variable [c.Ready] {q : Play c} {r : ℝ}

-- Agreement after pullback strictly below gives agreement in lab jets
-- up to and including the barrier, by density.

lemma View.recover (hr : Room j r)
    (hd : q.toStage = j.base.toStage) (hs : q.Solves) (hc : q.Charts ⊤)
    {b : TenF} (hb : ∀ x : X 4, dist x.tail focus < r → CAt (↑(workHi c) + 1 + 1) b x)
    (hm : EqOn b q.pull (below j r univ ∩ PBH.bay j.D)) :
    View j r q (pullTen q.psi b) := by
  have hreg {x : X 4} (hx : dist x.tail focus < r) :
      CAt (↑(workHi c) + 1 + 1) (pullTen q.psi b) (q.phi x) := by
    apply cAt_pullTen ((hc.psi_reg _).lower le_top)
    rw [hc.psi_phi]; exact hb x hx
  refine ⟨fun {x} hx => JEq.of_closure ((hreg hx.1).lower (by budget c [])) ?_ ?_,
    fun hx => hreg hx⟩
  · refine hs.sol.reg.g _ ⟨x, ⟨?_, trivial⟩, rfl⟩
    rw [hd]; exact hr.domain hx
  · have hu := hr.dense_below_bay (I := univ) (by simp) hx
    refine closure_mono ?_ (mem_closure_image (hc.phi_reg _).continuousAt hu)
    rintro _ ⟨y, hy, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    rw [← hc.psi_phi y] at hy
    filter_upwards [(hc.psi_reg _).continuousAt (mem_interior_iff_mem_nhds.mp hy)] with z hz
    conv_rhs => rw [← Pane.recovered_pull hc]
    exact pullTen_congr (EventuallyEq.refl ..) (hm hz)

variable (h : World v K p)

include h in
-- Base replacement via repaired regular part.
lemma pale :
    ∃ b : TenF, Periodic b j.root.L ∧ (∀ x, CAt ⊤ b x) ∧
      EqOn b j.base.pull (j.D.core ∩ j.D.punct) := by
  obtain ⟨_, hd⟩ := h.deck.nest.sturdy
  refine ⟨Tail.regPart j.D j.base.pull,
    Tail.regPart_periodic hd h.deck.nest.echo (fun _ _ => h.deck.pull_periodic _),
    fun x => ?_, Tail.regPart_eqOn hd _⟩
  exact UCAt.cAt (h.deck.pull.smooth.sym_regPart
    (.const _ hd) (Ev.const_iff.mpr .univ) (.one _ le_rfl _) x (by simp)).uc

include h in
-- Along the sequence use base-repaired + the regular part of the
-- slow deviation. Transfer gives agreement strictly below.
lemma glimmer : Nonempty (Glimmer j p) := by
  obtain ⟨b, hp, hb, hm⟩ := pale h
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨e, he⟩ := hf.split
  obtain ⟨d, hd, hlow⟩ := h.below_uniform hf he
  obtain ⟨r₀, hr₀⟩ := room_exists h.deck.sound
  let r := min r₀ d
  have hr : Room j r := hr₀.smaller (lt_min hr₀.pos hd) (min_le_left ..)
  have hc := h.base_charts_smooth
  have ha {x} (hx : x ∈ below j r univ ∩ PBH.bay j.D) : b x = j.base.pull x :=
    hm ⟨hr.core hx.1.2, PBH.bay_punct hx.2⟩
  refine ⟨r, pullTen p.psi (b + e), pullTen j.base.psi b, hr, ?_,
    View.recover hr rfl h.deck.host.solves hc (fun _ _ => (hb _).lower le_top) @ha,
    ?_, ?_⟩
  · have hu : Ev (∀ x, dist x.tail focus < r → CAt (↑(workHi c) + 1 + 1) e x) := by
      refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
      simpa using (he.regular x (hx.mono fun hx => ⟨trivial, hr.cove hx⟩)).uc
        (workHi c + 1 + 1) le_top
    evt [h.stage, h.approx.solves, h.charts_smooth, hu, hlow] with hst hs hc hu hl
    refine View.recover hr hst hs hc (fun x hx => ((hb x).lower le_top).add (hu x hx)) ?_
    intro x hx
    have hy : ‖j.D.rel x‖ < d := by
      simpa [Drum.rel, hr.center, dist_eq_norm] using hx.1.2.1.trans_le (min_le_right ..)
    rw [Pi.add_apply, ha hx, ← hl x hy hx.2, Pi.sub_apply, add_sub_cancel]
  · exact congrFun ((shift_pullTen hc.psi_shift_one b).trans
      (congrArg (pullTen _) (funext hp)))
  · intro x y hx hy
    apply h.recover_cv hx
    refine (CvJet.fixed (hb y) hx).perturb_scale ?_ (Companion.fee K j)
    have he' : Ev (dist x.tail focus < r) :=
      (hx.post X.continuous_tail.continuousAt).eventually (Metric.isOpen_ball.mem_nhds hy)
    simpa using he.regular x (he'.mono fun hx => ⟨trivial, hr.cove hx⟩)

variable {t : ℝ} {g : TenF}

omit [c.Ready] in
lemma center (hr : Room j r) (t) : (line t).tail ∈ underLo j r :=
  line_tail.symm ▸ hr.center_mem

omit [c.Ready] in
lemma View.source (hv : View j r q g) (hr : Room j r) :
    JEq (q.ray t) c.W g q.g :=
  hv.met (center hr t)

namespace Glimmer
omit [c.Ready]
variable (m : Glimmer j p)
include m

lemma smooth {x : X 4} (hx : dist x.tail focus < m.r) : CAt ⊤ m.G (j.base.phi x) :=
  (m.cv cv_const hx).reg

lemma inside (t) : dist (line t).tail focus < m.r := by
  simpa only [line_tail, dist_self] using m.room.pos

lemma model : Steer.Model j.base m.G :=
  ⟨m.periodic, fun _ => m.smooth (m.inside _), fun w hw _ =>
    (m.limit.source m.room).jets w (Nat.cast_le.mpr (by omega))⟩

end Glimmer

/-! ## Smooth motor convergence -/

open ContinuousLinearMap
variable {s : ℋ ℝ}

omit [c.Ready] in
lemma line_cv (hs : Cv s t) : CvJet ⊤ line s line t :=
  .fixed (by unfold CAt line; fun_prop) hs

lemma tape_read (hv : View j r q g) (hr : Room j r) (t) :
    tape (c.arity + 1) q.g (q.ray t) = tape (c.arity + 1) g (q.ray t) :=
  (hv.source hr).symm.tape (by budget c [])

include h

lemma slots_cv (hs : Cv s t) : CvJet ⊤ p.slots s j.base.slots t :=
  (CvJet.fixed (h.deck.slots _ trivial) hs).perturb_scale (h.slots s) (Companion.fee K j)

lemma ray_cv (hs : Cv s t) : CvJet ⊤ p.ray s j.base.ray t :=
  (h.cv_phi (line_cv hs).val).comp (line_cv hs)

lemma data_input (hs : Cv s t) :
    CvJet ⊤ (tape (c.arity + 1) p.par.base.data ∘ p.ray) s
      (tape (c.arity + 1) j.base.par.base.data ∘ j.base.ray) t := by
  have hh : j.base.Host := h.deck.host
  have hd : CAt ⊤ j.base.par.base.data (j.base.ray t) :=
    Ports.base_data hh.settings.base (hh.solves.charts.domain_subset hh.stage
      ⟨_, hh.stage.ray t, rfl⟩)
  have hr := ray_cv h hs
  have he : CvJet ⊤ p.par.base.data (p.ray s) j.base.par.base.data (j.base.ray t) := by
    refine (CvJet.fixed hd hr.val).congr ?_ EventuallyEq.rfl
    evt [h.stage] with h; rw [h]
  exact (he.tape_jet le_top).comp hr

-- Actual tape (!) on both sides; we can switch to the replacements
-- thanks to agreement through sufficiently many jets.

lemma metric_input (hs : Cv s t) :
    CvJet ⊤ (tape (c.arity + 1) p.g ∘ p.ray) s
      (tape (c.arity + 1) j.base.g ∘ j.base.ray) t := by
  obtain ⟨m⟩ := glimmer h
  have he : CvJet ⊤ m.g (p.ray s) m.G (j.base.ray t) :=
    m.cv (line_cv hs).val (m.inside t)
  refine ((he.tape_jet le_top).comp (ray_cv h hs)).congr ?_
    (.of_forall (tape_read m.limit m.room))
  exact m.views.mono fun hv => .of_forall (tape_read hv m.room)

variable {A : ℋ Eqn} {B : Eqn}

/-- The motor reads Jacobian coefficients fed by the metric tape; taking
this tape from below gives smooth convergence. -/
lemma band (hm : Mirror A B) : Band p j.base A B where
  mirror := hm
  limit := h.base_charts_smooth
  psi := h.cv_psi
  ray := ray_cv h
  mot {s t} hs := by
    have hh : j.base.Host := h.deck.host
    have hu := hh.usable t
    have ht := hu.temporal
    rw [Play.event_ray] at ht
    have hr : Cv p.rates j.base.rates :=
      tendsto_const_nhds.congr' (h.approx.fixed.mono fun hh => hh.2.symm)
    have hi := (data_input h hs).prodMk ((metric_input h hs).prodMk
      ((CvJet.const hr).prodMk (slots_cv h hs)))
    let dye := ((reader c).prod (Steer.desk c)).paint (Steer.desk c)
    exact hi.smooth (CAt.clm ((Source.smooth_velJac
      (b := tape _ j.base.g (j.base.ray t)) _ hu.good ht hu.valid).clm_comp
      (contDiffAt_const (c := pilot c))) dye)

-- The motor is periodic, so convergence bootstraps to continuity
-- for all times.

lemma plays (hb : Band p j.base A B) : Ev (OnAir p A) := by
  have hp : Ev (Function.Periodic (motor p) j.root.L) := by
    evt [h.host, h.stage] with hh he
    exact (show p.L = j.root.L from congrArg Stage.L he) ▸ motor_shift hh
  have ha : Ev (∀ t, ContinuousAt (motor p) t) := by
    refine Ev.forall_iff.mpr fun t => ?_
    obtain ⟨_, ht⟩ := time_jet_limit h.positive hp (fun _ _ => hb.mot) t
    exact (ht.uc 0 le_top).mono fun hh => hh.continuousAt
  evt [h.charts_smooth, ha, hb.mirror.closed (workHi c)] with hc ha he
  exact ⟨hc, continuous_iff_continuousAt.mpr ha, he⟩

/-! ## Equation extension -/

omit h
open Metric
variable {x : X 4} {T : ℝ}

lemma View.eqn (hv : View j r q g) (hx : x.tail ∈ underLo j r) :
    Pane.aligned q g x = q.alignedEqn x := by
  have he := (hv.met hx).lower (show (2 : ℕ∞) ≤ _ by budget c [])
  change _ = Pane.aligned q q.g x
  unfold Pane.aligned Wave.LinearEq.align Frozen.eWave
  rw [Frozen.input_eq_of_jets he.jets (s := q.frozen) rfl]

omit [c.Ready] in
lemma small (hr : Room j r) (hx : dist x.tail focus < r) : x ∈ tube 1 := by
  have := hr.cove_full (hr.cove_mono (by linarith only [hr.tail_pos]) (hr.cove hx))
  exact (interior_subset this).1

namespace Glimmer
variable (m : Glimmer j p)
include h m

-- Extend the replacement equation from a compact tube. We get the true
-- aligned equation on a lower window; for the limit keep the stronger
-- identification with the replacement equation in a whole neighborhood.

lemma canopy (T : ℝ) :
    ∃ r, 0 < r ∧ r ≤ m.r / 2 ∧ ∃ (A : ℋ Eqn) (B : Eqn),
      Mirror A B ∧ Ev (EqOn A p.alignedEqn (below j r (Icc 0 T))) ∧
      ∀ t ∈ Icc 0 T, B =ᶠ[𝓝 (line t)] Pane.aligned j.base m.G := by
  have charts := h.base_charts_smooth
  let F := line '' Icc 0 T
  have hf : IsCompact F := isCompact_Icc.image (by unfold line; fun_prop)
  let U := {x : X 4 | dist x.tail focus < m.r ∧ Temporal (unpack (m.G (j.base.phi x)))}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (X.continuous_tail.continuousAt (isOpen_ball.mem_nhds hx.1))
      (((m.smooth hx.1).continuousAt.comp (charts.phi_reg _).continuousAt).eventually
        (temporal_eventually hx.2))
  have sub : F ⊆ U := by
    rintro _ ⟨t, -, rfl⟩
    refine ⟨m.inside _, ?_⟩
    have hx := center m.room t
    rw [(m.limit.met hx).value]
    exact Pane.temporal h.deck.host.solves (m.room.domain hx)
  obtain ⟨d, hd, hs⟩ := hf.exists_cthickening_subset_open hu sub
  obtain ⟨A, B, hM, hA, hB⟩ := Mirror.extend hf.cthickening
    (fun x hx => (norm_le_len _).trans (small m.room (hs hx).1)) hu hs
    (fun hc hy => h.aligned_at hc
      ((charts.phi_tube (by norm_num)).mpr (small m.room hy.1)) (m.cv hc hy.1) hy.2)
  refine ⟨_, lt_min (half_pos m.room.pos) hd, min_le_left .., A, B, hM, ?_, ?_⟩
  · evt [m.views, hA] with hv he
    intro x hx
    have hz : x ∈ thickening d F := by
      refine mem_thickening_iff.mpr ⟨line (x 0), ⟨_, hx.1, rfl⟩, ?_⟩
      conv_lhs => lhs; rw [← X.cons_tail x]
      rw [dist_eq_norm, line, ← X.cons_sub, X.norm_cons]
      simpa [dist_eq_norm, hd] using (lt_min_iff.mp hx.2.1).2
    exact (he (thickening_subset_cthickening _ _ hz)).trans (hv.eqn
      (underLo_mono ((min_le_left ..).trans (half_le_self m.room.pos.le)) hx.2))
  · intro t ht
    have hx : line t ∈ thickening d F := self_subset_thickening hd _ ⟨_, ht, rfl⟩
    filter_upwards [isOpen_thickening.mem_nhds hx] with x hx
    exact hB (thickening_subset_cthickening _ _ hx)

omit h in
-- Along the line we can approach from below, so the model equation
-- genuinely reflects the original.
lemma glazed (he : ∀ t ∈ Icc 0 T, B =ᶠ[𝓝 (line t)] Pane.aligned j.base m.G) :
    Glazed j.base.alignedEqn B (fun _ => focus) T := by
  intro t ht
  have hx := center m.room t
  have hd := m.room.dense_below (I := univ) (by simp) hx
  obtain ⟨U, hs, ho, hm⟩ := _root_.mem_nhds_iff.mp (he t ht)
  refine closure_mono (interior_maximal ?_ (ho.inter isOpen_interior))
    (ho.inter_closure ⟨hm, hd⟩)
  exact fun _ hy => (hs hy.1).trans (m.limit.eqn (interior_subset hy.2).2)

-- Frozen data in the equation are locally the base ones in the lab
-- (mist). This gives the identification needed for steering.

lemma calibrated
    (he : ∀ t ∈ Icc 0 j.root.L, B =ᶠ[𝓝 (line t)] Pane.aligned j.base m.G) :
    Calibrated j.base B := by
  have hh := h.deck.host
  have hs : Steer.Steerable j.base := by
    intro g hg z hz u hu
    exact Steer.steerable h.deck.good h.control (g := g)
      ⟨hg.periodic, hg.smooth, hg.jets⟩ hz hu
  refine ⟨hh, hs, m.G, m.model, fun t ht => ?_⟩
  have hm : j.base.law.Mist (j.base.phi (line t)) :=
    hh.settings.mist hh.solves.periodic.slots t
  refine (he t ht).trans ?_
  filter_upwards [(h.base_charts_smooth.phi_reg _).continuousAt.eventually hm.ev] with y hm
  have hd : j.base.frozen.data (j.base.phi y) = j.base.par.base.data (j.base.phi y) := hm.data _
  unfold Pane.aligned Wave.LinearEq.align Frozen.eWave
  rw [Frozen.input_congr_at (g := m.G) EventuallyEq.rfl hd]

end Glimmer

/-! ## Labels and assembly -/

lemma View.label_eq (hv : View j r q g) (hx : x.tail ∈ underLo j r) :
    label q g x = label q q.g x := by
  have hd : fderiv ℝ g (q.phi x) = fderiv ℝ q.g (q.phi x) := by
    have he (i) : pd i g (q.phi x) = pd i q.g (q.phi x) :=
      (hv.met hx).jets [i] (by change ((1 : ℕ) : ℕ∞) ≤ _; budget c [])
    apply ContinuousLinearMap.ext
    intro y
    rw [fderiv_eq_sum, fderiv_eq_sum]
    simp_rw [he]
  unfold label; rw [hd]

omit [c.Ready] in
lemma View.tagged (hv : View j r q g) (hc : q.Charts ⊤)
    {F : X 4 → X 4} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (hp : ∀ t, Torus.Per (Wave.slice F t))
    (hr : ∀ x, dist (F x).tail focus < r) :
    Tagged (label q g ∘ F) := by
  refine ⟨fun t => (hp t).comp _, fun x => ?_⟩
  refine CAt.thenPost (CAt.lower hf.contDiffAt le_top) ?_
  exact (label_cv hc cv_const
    (CvJet.fixed ((hc.phi_reg _).lower le_top) cv_const)
    (CvJet.fixed ((hc.pose_reg _).lower le_top) cv_const)
    (CvJet.fixed (hv.reg (hr x)) cv_const)).reg

include h

lemma Glimmer.label_conv (m : Glimmer j p) {x : ℋ (X 4)} {y}
    (hx : Cv x y) (hy : dist y.tail focus < m.r) :
    CvJet ⊤ (label p m.g) x (label j.base m.G) y := by
  have ht := hx.post ((continuous_apply 0).continuousAt)
  exact label_cv h.base_charts_smooth hx (h.cv_phi hx) (slots_cv h ht).fst.fst
    ((m.cv hx hy).lower le_top)

/-- Production of a model for the source-exclusion argument. -/
public theorem screen (T : ℝ) : Nonempty (Screen j p T) := by
  obtain ⟨m⟩ := glimmer h
  obtain ⟨r, hr, hle, A, B, hm, ha, hb⟩ := m.canopy h T
  obtain ⟨C, hc, hs⟩ := hm.speed (isCompact_Icc (a := 0) (b := T))
  obtain ⟨F, hf, hp, he, ht, hi⟩ := Mirror.exists_tuck focus m.room.pos m.room.le_pi
  have hch := h.base_charts_smooth
  have hband := band h hm
  refine ⟨A, B, label p m.g ∘ F, label j.base m.G ∘ F, hband,
    m.limit.tagged hch hf hp ht, ?_, ?_, r, r / 4 / C, by positivity, ?_, m.glazed hb, ?_⟩
  · intro x
    rw [Function.comp_apply, he]
    exact label_shift hch m.periodic _
  · intro x y hx
    have hf := CvJet.fixed hf.contDiffAt hx
    exact ((m.label_conv h hf.val (ht y)).comp hf).lower le_top
  · have hl := hle.trans (half_le_self m.room.pos.le)
    evt [runway h, plays h hband, h.approx.fixed, h.approx.profile, m.views, ha, hs]
      with runway live fixed profile hv ha hs
    refine ⟨m.room.smaller hr hl, runway, live, hv.tagged live.toCharts hf hp ht,
      h.deck.nest.rates.trans fixed.2.symm,
      Tail.fitsLow_of_packed h.guard.packed m.room.toSound profile,
      fun hx => ?_, ha, C, hc, (mul_div_cancel₀ _ hc.ne').le, hs⟩
    rw [Function.comp_apply, hi _ (hx.1.le.trans hle)]
    exact hv.label_eq (underLo_mono hl hx)
  · rintro rfl; exact m.calibrated h hb

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage
