module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustIce -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance

-- internal

/-!
# Smooth convergence on the clean region

Also: local mirror (`mirror_aligned`). [V] M.

Two forms of the free linear equation:
`Pinned.eqn` (aligned tensor components),
`Play.alignedEqn` (lab tensor components),
both in aligned spacetime coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open Aug ER Pinned

variable {c : Source.Config}

/-! ## The pane: changing between lab and aligned descriptions -/

namespace Pinned.Pane

/-- Aligned linear equation computed from a lab metric. -/
@[expose] def aligned (q : Play c) (g : TenF) := (q.frozen.eWave g).align q.phi

variable {q : Play c}

theorem recovered_pull (hc : q.Charts ⊤) : pullTen q.psi q.pull = q.g := /-impl-/
  hc.pull_psi_phi le_top q.g

theorem temporal (hs : q.Solves) {x} (hx : x ∈ q.D) :
    Temporal (unpack (q.g (q.phi x))) := /-impl-/
  hs.sol.ok.temporal _ ⟨x, ⟨hx, trivial⟩, rfl⟩

-- begin internal

private theorem aligned_good (hc : q.Charts ⊤) {x} {g : TenF}
    (hg : Temporal (unpack (g (q.phi x)))) :
    ((aligned q g) x).p.Good := by
  have hx : Ray.ChartAt ⊤ q.phi x :=
    ⟨(hc.phi_reg _).lower le_top, Eventually.of_forall q.phi_time, (hc.phi_det le_top x).ne'⟩
  exact Wave.LinearEq.align_good (M := q.frozen.eWave g) hx (wp_good hg)

-- end internal

end Pinned.Pane

namespace Focus.Presented
open scoped Dominance

variable [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} (h : Presented v K p)
include h

section
omit [c.Ready]

theorem charts_smooth : Ev (p.Charts ⊤) := /-impl-/ by
  evt [h.approx.solves, h.approx.smooth] with hs hr
  exact { hs.charts with pose_reg := fun t => (hr t trivial).fst.fst }

theorem smooth_phi : Ev (COn ⊤ p.phi univ) := /-impl-/
  h.charts_smooth.mono fun hp x _ => hp.phi_reg x

theorem smooth_psi : Ev (COn ⊤ p.psi univ) := /-impl-/
  h.charts_smooth.mono fun hp x _ => hp.psi_reg x

end

theorem base_charts_smooth : j.base.Charts ⊤ := /-impl-/
  h.deck.play_charts

variable {x : ℋ (X 4)} {y : X 4}

theorem cv_ice (hc : Cv x y) (hy : y ∈ Cyl.tube 1) :
    CvJet ⊤ p.ice.data x j.base.ice.data y := /-impl-/
  (h.ice_pair hc hy).jet

theorem cv_phi (hx : Cv x y) : CvJet ⊤ p.phi x j.base.phi y := /-impl-/
  (h.phi_pair hx).jet

theorem cv_psi (hx : Cv x y) : CvJet ⊤ p.psi x j.base.psi y := /-impl-/
  (h.psi_pair hx).jet

/-- Smooth convergence of lab metrics underlies that of the aligned operators. -/
theorem aligned_at (hc : Cv x y) (ht : j.base.phi y ∈ Cyl.tube 1)
    {g : ℋ TenF} {g₀} (hg : CvJet ⊤ g (p.phi x) g₀ (j.base.phi y))
    (hm : Temporal (unpack (g₀ (j.base.phi y)))) :
    Mirror.At (Pane.aligned p g) x (Pane.aligned j.base g₀) y := /-impl-/ by
  have good : Ev ((Pane.aligned p g x).p.Good) := by
    evt [h.charts_smooth, hg.val.eventually (ER.temporal_eventually hm)] with hp hg
    exact Pane.aligned_good hp hg
  refine ⟨?_, good, Pane.aligned_good h.base_charts_smooth hm⟩
  have hp := h.cv_phi hc
  have hf := (h.lab_pair hp.val ht).data.jet
  have he := Frozen.eWave_cvJet (hg.lower le_top) hm hf
  exact ((he.comp hp).prodMk (h.chart_pair hc).jet).smooth
    (g₀ := fun z : Wave.Coeff IdS × Wave.Change => z.1.pull z.2)
    (Wave.Coeff.cAt_pull contDiffAt_id.fst contDiffAt_id.snd)

theorem recover_cv (hc : Cv x y) {b : ℋ TenF} {b₀} (hb : CvJet ⊤ b x b₀ y) :
    CvJet ⊤ (pullTen p.psi b) (p.phi x) (pullTen j.base.psi b₀) (j.base.phi y) := /-impl-/ by
  have hp := h.cv_psi (h.cv_phi hc).val
  have hb' : CvJet ⊤ b (p.psi (p.phi x)) b₀ (j.base.psi (j.base.phi y)) := by
    rw [h.base_charts_smooth.psi_phi]
    refine ⟨fun i hi => ?_, hb.reg, fun w hw => ?_⟩
    · evt [h.charts_smooth, hb.uc i hi] with hp hb
      rwa [hp.psi_phi]
    · apply (hb.cv w hw).congr'
      evt [h.charts_smooth] with hp
      rw [hp.psi_phi]
  exact (hp.pull_metric (hb'.clm unpackCLM)).clm packCLM

/-! ## Clean points -/

omit [c.Ready] in
theorem clean_open : IsOpen (interior j.arena \ j.lines) := /-impl-/ by
  have hs := h.guard.toSound
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have ha : y ∉ closure j.lines := fun h' => hy.2 <| hs.tubes_closed h.deck
    (mul_nonneg (by norm_num) hs.pos.le) ⟨h', (interior_subset hy.1).2⟩
  filter_upwards [isOpen_interior.mem_nhds hy.1,
    isClosed_closure.isOpen_compl.mem_nhds ha] with y hy ha
  exact ⟨hy, fun hm => ha (subset_closure hm)⟩

-- begin internal

/-- At the point under test (with limit off the axis) costs are bounded. Hence away from
nodes there's power-accurate coupling for the slow field and polynomial costs for the wave. -/
private theorem slow_pair {f : ℋ Image} (hf : Resolves j K p f)
    (hx : Ev (x ∈ j.arena)) (hc : Cv x y) (hy : y ∈ j.D.punct) (ha : y ∉ j.nodes) :
    j.Outer x ∧ Robust.Couple K (j.drift K.val) x y f.slow j.base.pull := by
  have hs := h.guard.toSound
  have ho : j.Outer x := ⟨hx, Job.Away.cv (hs.vertices_closed h.deck
    (mul_nonneg (by norm_num) hs.pos.le)) hc ha⟩
  exact ⟨ho, hc, (h.phi_pair hc).cost,
    h.deck.pull_smooth y ⟨h.wedge_cv (hx.mono (·.1)) hc, hy⟩,
    (hf.slow x ho).cost (j.cost_local h.deck.sound hy hc)⟩

-- end internal

section

variable (hx : Ev (x ∈ j.arena)) (hc : Cv x y) (hy : y ∈ j.D.punct) (ha : y ∉ j.lines)
include hx hc hy ha

/-- Full smooth convergence of the pulled-back metric at arena points with
limit off axis and beam lines, since the wave is turned off there. Includes at the boundary. -/
theorem clean_pull : CvJet ⊤ p.pull x j.base.pull y := /-impl-/ by
  obtain ⟨f, hf⟩ := h.image
  have hs := h.guard.toSound
  obtain ⟨U, hu, hd⟩ := hf.dark_nhds h.deck hs hy ha
  have hdark : Ev (x ∈ f.dark) := by
    evt [hd, hc.eventually hu, hx] with hd hu hx
    exact hd ⟨hu, hx⟩
  have hn : y ∉ j.nodes := fun h => ha (hs.vertices_tubes
    (mul_nonneg (by norm_num) hs.pos.le) h)
  exact (h.slow_pair hf hx hc hy hn).2.jet.congr (hf.germ_dark hdark) (EventuallyEq.refl ..)

theorem clean_eqn : CvJet ⊤ (eqn p) x (eqn j.base) y := /-impl-/ by
  have hy' := h.wedge_cv (hx.mono (·.1)) hc
  refine Frozen.eWave_cvJet ((h.clean_pull hx hc hy ha).lower le_top) (h.base_temporal hy')
    (h.cv_ice hc ?_)
  exact (h.base_charts_smooth.phi_tube (by norm_num)).mp
    (h.base_charts_smooth.domain_subset h.deck.host.stage ⟨_, hy', rfl⟩)

-- begin internal

private theorem clean_at : Mirror.At p.alignedEqn x j.base.alignedEqn y := by
  have hy' := h.wedge_cv (hx.mono (·.1)) hc
  refine h.aligned_at hc (h.base_charts_smooth.domain_subset h.deck.host.stage ⟨_, hy', rfl⟩) ?_
    (Pane.temporal h.deck.host.solves hy')
  have hg := h.recover_cv hc (h.clean_pull hx hc hy ha)
  rw [Pane.recovered_pull h.base_charts_smooth] at hg
  refine hg.congr ?_ (EventuallyEq.refl ..)
  evt [h.charts_smooth] with hp
  rw [Pane.recovered_pull hp]

-- end internal

theorem clean_aligned : CvJet ⊤ p.alignedEqn x j.base.alignedEqn y := /-impl-/
  (h.clean_at hx hc hy ha).jet

end

/-- Thus around compact *interior* clean sets we can construct a smoothly
converging comparison model by cutoff. -/
theorem mirror_aligned {S : Set (X 4)} (hs : IsCompact S)
    (hu : S ⊆ interior j.arena \ j.lines) :
    ∃ (A : ℋ (Wave.LinearEq IdS)) (B : Wave.LinearEq IdS),
      Mirror A B ∧ Ev (EqOn A p.alignedEqn S) ∧ EqOn B j.base.alignedEqn S := /-impl-/ by
  have hd : S ⊆ j.base.D := fun _ hx => (interior_subset (hu hx).1).1
  refine Mirror.extend hs (fun x hx => (norm_le_len _).trans (h.deck.host.stage.small (hd hx)))
    h.clean_open hu ?_
  intro x y hc hy
  exact h.clean_at (hc.eventually (mem_interior_iff_mem_nhds.mp hy.1)) hc
    (interior_subset hy.1).2 hy.2

/-! ## Bounds through the beams (off the nodes) -/

-- begin internal

/-- Around beams as well, combine polynomial bounds through any fixed order,
then transport them to operators in either frame via `Robust.Ice`. -/
private theorem mod_pair (hc : Cv x y) (hy : y ∈ interior j.arena) (ha : y ∉ j.nodes)
    (n : ℕ) :
    Robust.CMod K n p.alignedEqn x ∧ Robust.CMod K n (eqn p) x := by
  have hx : Ev (x ∈ j.arena) := hc.eventually (mem_interior_iff_mem_nhds.mp hy)
  suffices hp : Robust.CMod K (n + 2) p.pull x from
    ⟨h.aligned_cmod (hx.mono (·.1)) hc ((h.pull_mod_iff hc).mp hp),
      h.pin_cmod (hx.mono (·.1)) hc hp⟩
  obtain ⟨f, hf⟩ := h.image
  have hy' := (interior_subset hy).2
  obtain ⟨ho, hs⟩ := h.slow_pair hf hx hc hy' ha
  suffices hw : Robust.CMod K (n + 2) (p.pull - f.slow) x by
    simpa using hw.add (hs.mod _)
  have hw := (h.wave hf ho).cost (c' := fun _ => K.val) (fun i => by
    dominance only [j.cost_local (G := K.g) h.deck.sound hy' hc i])
  unfold a at hw
  exact ⟨hw.uc _ le_top, fun w _ => by
    dominance! only [hw.bound_iso w le_top, j.ρ_local (G := K.g) h.deck.sound hy' hc j.m]⟩

-- end internal

theorem poly_aligned_inner (hc : Cv x y) (hy : y ∈ interior j.arena) (ha : y ∉ j.nodes) :
    UCAt ⊤ p.alignedEqn x ∧ ∀ w, K.Modt (pds w p.alignedEqn x) := /-impl-/
  have hh := fun n => (h.mod_pair hc hy ha n).1
  ⟨fun n _ => (hh n).reg, fun w => (hh _).bound w le_rfl⟩

theorem poly_eqn (hc : Cv x y) (hy : y ∈ interior j.arena) (ha : y ∉ j.nodes) :
    UCAt ⊤ (eqn p) x ∧ ∀ w, K.Modt (pds w (eqn p) x) := /-impl-/
  have hh := fun n => (h.mod_pair hc hy ha n).2
  ⟨fun n _ => (hh n).reg, fun w => (hh _).bound w le_rfl⟩

end Focus.Presented

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
