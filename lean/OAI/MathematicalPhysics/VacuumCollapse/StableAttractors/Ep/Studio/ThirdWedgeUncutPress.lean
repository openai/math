module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutMill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutInner
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutFields
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI

/-!
# Bringing the studio together

Under assumptions collected in `Day`, draw out consequences (`Seal`) of
coupling and geometry applied to our actual choice of uncut draft.

Highlights:
* `Seal`: for one knob; leads to `PlanBook`.
* `Seal.clear`: germ identity near axis away from cusp band.
* Solver-speed reels (`open_through`, `still_filled`) for auxiliary estimates and solvers.
* `Tangent`: station direction correction / bridge trick.
* `Engines.predict_lab`: predicts lab component over station at macro
  points, with error `ε 0.72`, i.e., even smaller than the read gain
  `ε 0.65`. Used on the uncut solution by `View`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price

open ER Wedge Ribbon Function Filter Topology
open scoped Accelerate FastAdditive

variable [Epoch]

/-- Context for an individual chosen draft (`Pick`, at `k`); used under
`[Climate] [Ladder]`. From `today` this works at all admissible knobs. -/
structure Seal (k : ℋ Knob) : Prop extends StudioOK where
  knob : GoodKnob k

-- unconditional definitional identities, crossing the private facade

section
variable [Cur] (k : Knob)

theorem host_eq : gHostOn k = globalHost (uDraftOn k) := by rfl

theorem total_eq : gUOn k = gHostOn k + uWavesOn k := by rfl

theorem waves_eq : uWavesOn k = waves k (uDraftOn k) := by rfl

theorem noise_eq : uNoiseOn k ∘ chartOn k = noise k (uDraftOn k) := by rfl

variable {k} {i : Kit.Lens} {j : ℤ}

theorem EchoAt.uTube (e : EchoAt k (uDraftOn k) i j) :
    uTubeOn k (i.shift j) = uTubeOn k i := e.tube

theorem EchoAt.uFields (e : EchoAt k (uDraftOn k) i j) :
    uFieldsOn k (i.shift j) = uFieldsOn k i := e.fields

end

/-- Chosen sample, including the regular part. -/
abbrev duo [Cur] (k : Knob) : Sample := (uDraftOn k, uPartOn k)

variable [Ladder] [Climate]

omit [Climate] in
theorem tail_acc : (kAcc : ℝ) ≤ nTail - 1 := by
  have a : kAcc + 1 ≤ cfg.r := by
    change 60 * root / 100 + 1 ≤ root; have := root_large; omega
  have p : 0 < cfg.α := by change 0 < α; dominance only
  rw [le_sub_iff_add_le]
  exact (show (kAcc : ℝ) + 1 ≤ cfg.r by exact_mod_cast a).trans
    (le_add_of_nonneg_right (by positivity))

omit [Climate] in
theorem host_wide : kHost ≤ kWide := le_trans (by have := host_page; omega) page_le

/-! ## Reading off the solution -/

namespace Seal

variable {k : ℋ Knob} (h : Seal k)
include h

theorem solution : Solution k (uDraftOn k) :=
  h.engines.solution h.knob

theorem trial : Trial (uDraftOn k) (uPartOn k) :=
  (h.engines.successful k h.knob).1

theorem seat : Seat spool (duo k) :=
  ⟨⟨h.ok, h.trial.close⟩, h.engines.fixed h.solution.toAdmits⟩

theorem recorded : Recorded k (uDraftOn k) :=
  h.single h.knob h.solution.toAdmits

theorem full : (uReel k).Full :=
  h.recorded.filled.full

theorem center : (uReel k).Center (fun _ => uLoomOn k) 1 :=
  h.recorded.filled.center (rollup k (uDraftOn k))

theorem support : (uReel k).Support (fun _ => uLoomOn k) := h.reels.support h.full.toValid h.center

theorem ledger : (uReel k).Ledger (fun _ => uLoomOn k) 1 := h.reels.ledger h.full h.center

theorem periodic :
    Ev (Cyl.Periodic (uNoiseOn k) Δ ∧ Cyl.Periodic (uWavesOn k) Δ) :=
  h.recorded.periodic h.reels

theorem echo :
    Ev (∀ i : Kit.Lens, i.Ok → ∀ j,
      uSeedOn k (i.shift j) = uSeedOn k i ∧
      uIncOn k (i.shift j) = uIncOn k i ∧
      uTubeOn k (i.shift j) = uTubeOn k i ∧
      uFieldsOn k (i.shift j) = uFieldsOn k i) := by
  evt [h.recorded.echo] with e
  intro i hi j
  have s := e i hi j
  exact ⟨s.seed, s.inc, s.uTube, s.uFields⟩

theorem sound : Ev (album.Sound (uTubeOn k)) :=
  h.recorded.sound h.reels

theorem write_periodic {E : Type} [Zero E] [MulActionWithZero ℝ E]
    {m : ℋ (Kit.Lens → X 4 → E)}
    (q : Ev (∀ i : Kit.Lens, i.Ok → m (i.shift 1) = m i)) :
    Ev (Cyl.Periodic (album.write (uTubeOn k) m) Δ) := by
  evt [q, h.recorded.echo, h.recorded.sound h.reels] with p e d
  exact written_periodic d (fun i a => e i a _) p

/-- We may relax the slow rate (later use `RSolver`). -/
theorem seat_any {R : ℋ ℝ} (r : Ev (RI ≤ R ∧ R ≤ RSolver)) :
    Seat (roll R) (duo k) := by
  have o := h.reels.roll_ok r
  have d : K.g.Dom RI R := by dominance only [r.mono And.left]
  have le := (h.ok.good Climate.rim).le (o.good Climate.rim) (Ev.all rfl) d (fun _ _ => .refl)
  exact ⟨⟨o, h.trial.close.cost le⟩, h.seat.fixed⟩

/-- Host split estimate and slot control, with station comparison, at any such rate. -/
theorem inner {R : ℋ ℝ} (r : Ev (RI ≤ R ∧ R ≤ RSolver)) :
    InnerBook (roll R) k := by
  have s := h.seat_any r
  have le : K.g.Dom (ε (0.60 - 0.001)) (H.val ^ (-0.58 : ℝ)) := by unfold ε; dominance only
  refine ⟨s.tiny, s.host, s.slots, s.near, s.start.host.mono (fun _ => le), fun t => ?_⟩
  evrw [← Climate.fw.slots]
  exact (s.start.slots t).mono le

/-- Coupled acceleration residual negligible. -/
theorem residual (b : ℝ) :
    spool.Force (fun _ => K.val ^ b) ((uDraftOn k).acc + uNoiseOn k ∘ chartOn k) :=
  Split.mono (h.solution.solved _) fun _ => ε_asK b

theorem residual_low {x : ℋ (X 4)} (m : Ev (x ∈ (drum 100).wedge)) :
    Evap kAcc ((uDraftOn k).acc + uNoiseOn k ∘ chartOn k) x :=
  Evap.of_rate (r := RI) (by dominance only) (fun a =>
    (h.residual a).sym_low (h.ok.good Climate.rim) m le_rfl tail_acc)

/-! ## Estimates for `PartBook` -/

omit h [Ladder] [Climate] in
theorem partTracks {G : ℋ TenF} (a : Ev (∀ t, Track (uDraftOn k) G t)) :
    PartTracks k G :=
  ⟨a.mono (fun g t => frame_of_slots (g t).slots), a.mono (fun g t => (g t).slots),
    a.mono (fun g t => (g t).skew_zero)⟩

theorem part_per : Ev (Cyl.Periodic (gPartOn k) Δ) := by
  evt [h.trial.periodic, h.trial.part] with p b
  intro x
  have e := shift_echo .back (pose_periodic p) x
  change (uDraftOn k).back _ = (uDraftOn k).back x + _ at e
  change uPartOn k ((uDraftOn k).back _) = _
  rw [e]
  exact b _

theorem under_tape {x : ℋ (X 4)} (m : Ev (chartInvOn k x ∈ spool.slow.under)) :
    Ev (tape kHost (gHostOn k) x = tape kHost (gPartOn k) x) :=
  (h.seat.under m).mono fun j => j.tape (by exact_mod_cast host_wide)

theorem part : PartBook k := by
  have s := h.seat
  have p := s.proper.periodic
  evrw [s.fixed] at p
  have e := Ev.imp_iff.mp p h.trial.periodic
  simp only [Ev.and_iff] at e
  obtain ⟨_, p1, p2, p3, p4⟩ := e
  have low : (kHost : ℕ∞) ≤ kWide := by exact_mod_cast host_wide
  exact {
    periodic := h.trial.periodic
    aligned := h.trial.aligned
    trim := s.fixed
    per_host := p1, per_lab := p2, per_acc := p3, per_slots := p4
    per_part := h.trial.part
    per_gPart := h.part_per
    extends_host := s.ext
    host_tracks := partTracks (Ev.forall_iff.mpr fun t => s.global_track t)
    part_tracks := partTracks (s.tracks.mono fun g t => ⟨(g t).2.1, (g t).2.2⟩)
    tape_eq := Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.under_tape
    axis_tape := Ev.forall_iff.mpr fun t => h.under_tape (s.axis_mem t)
    frame_compact := s.compact
    temporal := s.temporal
    low m := (s.low_part m).lower low
    low_lab m := ((s.low_part m).comp (s.low_back _).fits_one).lower low
    high m := (s.host _).regular m
    high_lab {x} m := ((s.host _).regular m).comp ((s.clear.at_ (x 0)).fits .back)
  }

/-! ## Clearance -/

theorem product {i : ℋ Kit.Lens} (hi : Ev i.Ok) :
    ((uReel k).reed i).InnerProduct (rail i) ((uReel k).seed i) :=
  h.workshop.inner hi (h.full.inner hi) (h.full.seed hi)

/-- Ribbon zone pinches towards v = 0 at rate ρ as we approach the axis. -/
theorem cuff {x : ℋ (X 4)}
    (z : Ev (chartOn k x ∈ album.zone (uTubeOn k))) (cv : Cv ((drum 100).rel x) 0) :
    ordinary.Dom ((drum 100).v x) ((drum 100).ρ x) := by
  obtain ⟨i, y, hi, my, e⟩ := (uReel k).cover_iff.mp z
  change Ev (album.place (uTubeOn k) i y = chartOn k x) at e
  have p : On (rail i) y := by
    evt [my, hi, h.workshop.legit] with my hi leg
    exact ⟨my.1, my.2.1, my.2.2.trans (sub_le_self _ (leg.width i hi).le)⟩
  have place := ((h.product hi).placed p).2.1
  have kback : Ev ((uLoomOn k).back (album.place (uTubeOn k) i y) = x) := by
    evrw [e]
    exact h.seat.clear.left.mono (fun l => l _)
  change FitsCase _ _ _ ((uLoomOn k).back (album.place (uTubeOn k) i y)) at place
  evrw [← kback]
  exact place.cuff (cv.congr_ev (kback.mono fun e => congrArg (drum 100).rel e.symm))

theorem cuff_out {x : ℋ (X 4)}
    (tiny : Ev (‖(drum 100).rel x‖ ≤ rimDelta ^ (0.09 * α)))
    (band : Ev (0.0005 * rimWidth * (drum 100).ρ x ≤ |(drum 100).v x|)) :
    Ev (chartOn k x ∉ album.zone (uTubeOn k)) := by
  rw [Ev.not_iff]
  intro z
  have cv : Cv ((drum 100).rel x) 0 := by
    have q : 0 < 0.09 * α := by dominance only
    have p : Cv (rimDelta ^ (0.09 * α)) 0 := by
      simpa [Real.zero_rpow q.ne'] using Climate.rim.deltaCv.rpow_const (Or.inr q.le)
    exact Gauge.Dom.cv_zero (.of_le (tiny.mono fun a => a.trans (le_abs_self _))) p
  obtain ⟨C, d⟩ := h.cuff z cv
  have s : Ev (drum 100).Sound := (h.ok.good Climate.rim).sound
  suffices Ev False by simp at this
  evt [d, h.support.inside z, s, band, Climate.rim.widthLarge (2000*C+1)] with d m s b r
  exact (Tail.abs_gap s.weights (a := C) (by linarith only [r]) m.2 b).not_ge
    (by simpa [abs_of_nonneg (s.ρ_nonneg x)] using d)

omit [Ladder] [Climate] in
theorem cusp : Ev (∀ x ∈ (drum 95).punct,
    0.0005 * rimWidth * (drum 95).ρ x ≤ |(drum 95).v x| →
    (uDraftOn k).host =ᶠ[𝓝 x] (uDraftOn k).rem) :=
  h.msg.cusp.mono (fun a => a k (uDraftOn k) rfl)

theorem waves_off {x : ℋ (X 4)} (out : Ev (x ∉ album.zone (uTubeOn k))) :
    Ev (uWavesOn k =ᶠ[𝓝 x] 0) := by
  have e : Ev (album.Sound (uTubeOn k)) := h.support.sound.mono fun s => s.sound
  evt [out, e]
  unfold uWavesOn Album.waves; exact e.absent out _

/-- Near axis, past the cusp band's cutoff, the metric germ is purely the
remainder: ribbon zone misses this region, and cusp source piece is also
cut off. -/
theorem clear : Ev (∀ x ∈ (drum 95).wedge ∩ (drum 95).punct,
    ‖(drum 95).rel x‖ ≤ rimDelta ^ (0.09 * α) →
    0.0005 * rimWidth * (drum 95).ρ x ≤ |(drum 95).v x| →
    (gUOn k ∘ chartOn k) =ᶠ[𝓝 x] (uDraftOn k).rem) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x m tiny band
  have off := h.waves_off (h.cuff_out tiny band)
  have ct : Ev (ContinuousAt (chartOn k) x) :=
    ((h.seat.clear.at_ (x 0)).fits .fwd).uc.continuous
  evt [m, punct95_inside, off, ct, band, h.cusp, h.part.extends_host]
    with m i off ct band cusp ext
  have w : ∀ᶠ y in 𝓝 x, y ∈ (drum 100).wedge := mem_interior_iff_mem_nhds.mp (i m)
  rw [total_eq]
  filter_upwards [w, ct.eventually off, cusp x m.2 band] with y my hy eq
  rw [comp_apply, Pi.add_apply, hy, Pi.zero_apply, add_zero]
  exact (ext my).trans eq

end Seal

/-! ## Widening the uncut reel to solver speed

This is used on both the constraint and reduced-equation sides. On
the latter we'll also use it to plot through the uncut ribbons by
varying just the looming host.
-/

abbrev wheel := roll RSolver

omit [Climate] in
theorem fastest : Ev (RI ≤ RSolver ∧ RSolver ≤ RSolver) :=
  (show Ev (RI ≤ RSolver) by unfold RSolver; dominance only).mono fun a => ⟨a, le_rfl⟩

omit [Climate] in
theorem loosen : K.g.Dom RI RSolver := by unfold RSolver; dominance only

variable {j : ℕ}

/-- Open through the chosen fields: allow any fit plot of hosts at the solver rate.
Here we need not vary the prescriptions. -/
def openMill (k : ℋ Knob) (L : ℋ (X j → Loom)) (pc : ℋ (ℝ → X j)) : Mill j where
  R := RSolver
  L := L
  pc := pc
  seed i _ := uSeedOn k i
  inc i _ := uIncOn k i

abbrev stillMill (k : ℋ Knob) : Mill 0 := openMill k (fun _ => uLoomOn k) 1
abbrev stillFabric (k : ℋ Knob) : ℋ (Fabric 0) := fun i _ => uFieldsOn k i

abbrev stillReel (k : ℋ Knob) := (stillMill k).reel 0 (stillFabric k)

namespace Seal
variable {k : ℋ Knob} (h : Seal k)
include h

theorem wheeled : Seat wheel (duo k) := h.seat_any fastest

variable {L : ℋ (X j → Loom)} {q : ℋ (X j)} {pc : ℋ (ℝ → X j)}

theorem open_ready (fit : ReedFit ⟨L, q, RSolver, pc⟩) : (openMill k L pc).Ready q := by
  let m := openMill k L pc
  have rate : K.g.Dom RI m.R := loosen
  have load {i : ℋ Kit.Lens} (ok : Ev i.Ok) : (m.reed q).Loaded (rail i) (m.seed i) :=
    Reed.loaded_const (seed_bump (h.full.seed ok).base rate).1
  refine ⟨fit, load, ?_⟩

  intro i ok
  have val : (m.test i).Valid := (h.workshop.inner ok (fit.inner ok) (load ok)).test
  have slice := Mill.staticSlice (m := raw k (uDraftOn k)) (r := m) rate 0 i
  exact (h.full.inc ok).slice (h.product ok).test val slice (.all rfl)

theorem open_through (fit : ReedFit ⟨L, q, RSolver, pc⟩) (e : Ev (L q = uLoomOn k)) :
    ∃ Q : ℋ (Fabric j), (openMill k L pc).Filled q Q ∧
      (openMill k L pc).Hits q Q k (uDraftOn k) :=
  (h.open_ready fit).through h.reels h.workshop h.recorded.filled
    ⟨e, .all (fun _ => rfl), .all (fun _ => rfl)⟩

theorem still_ready : (stillMill k).Ready 0 :=
  h.open_ready (h.wheeled.fit h.workshop.toCatalogued fastest)

/-- Reinterpret the actual fields themselves as a filling at solver speed. -/
theorem still_filled : (stillMill k).Filled 0 (stillFabric k) := by
  exact ⟨h.still_ready, fun ok =>
    h.recorded.filled.freeze h.workshop h.still_ready loosen ok⟩

theorem still_full : (stillReel k).Full := h.still_filled.full

end Seal

/-! ## Station tangent for the prediction

Use the acceleration Taylor estimate and station inversion one more time.
The configured station increment `d₀ = x - still` evolves the right
message. Its station acceleration is small (exponent 0.75), essentially
the size of the feedback. Correct the increment by a small station response
to zero this acceleration *exactly*. This allows applying the station
bridge to identify Eulerian linear response.
-/

variable {S : Spool} {x d : ℋ Sample} {z : ℋ (X 4)}

omit [Ladder] [Climate] in
private theorem per_smul {e : ℋ Draft} (hp : Ev e.Periodic) (c : ℋ ℝ) : Ev (c • e).Periodic :=
  hp.mono fun h => ⟨fun s => congrArg (c • ·) (h.frame s), fun y => congrArg (c • ·) (h.rem y)⟩

/-- Periodic, exactly solved station direction. -/
structure Tangent (S : Spool) (c : ℋ ℝ) (d : ℋ Sample) : Prop where
  tiny : Tiny S (fun _ => c) d
  periodic : Ev d.1.Periodic
  solved : Ev (Set.EqOn (still.dacc d.1) 0 (drum 100).wedge)

namespace Tangent
variable {c : ℋ ℝ} {y : ℋ (Aug.Run cfg ℝ)} {m : ℋ Source.Profile}
omit [Ladder] [Climate]

theorem smul (h : Tangent S c d) (r : ℋ ℝ) : Tangent S (r * c) (r • d) := by
  refine ⟨h.tiny.smul r, per_smul h.periodic r, ?_⟩
  evt [h.solved] with hs
  intro z hz
  change still.dacc (r • d.1) z = 0
  rw [dacc_scale, Pi.smul_apply, hs hz, Pi.zero_apply, smul_zero]

/-- Read Eulerian derivative off the corresponding linearized orbit. -/
theorem read (h : Tangent S c d) (inv : Inversion) (hs : S.Ok)
    (echo : Ev (d.1.msg = m)) (hm : Ev (Source.Valid m))
    (hy : Ev (station.orbit.LinOrbit (.ofProfile m) y)) :
    Ev (Set.EqOn (still.dlab d.1) y.g (still.chart '' (drum 100).wedge)) := by
  evrw [← echo] at hm
  evrw [← echo] at hy
  exact inv.bridge hs h.periodic h.tiny.small h.solved hm hy

theorem read_scaled (h : Tangent S c d) (inv : Inversion) (hs : S.Ok)
    {r : ℋ ℝ} (hr : Ev (0 < r))
    (echo : Ev (d.1.msg = r • m)) (hm : Ev (Source.Valid m))
    (hy : Ev (station.orbit.LinOrbit (.ofProfile m) y)) :
    Ev (Set.EqOn (still.dlab d.1) (r • y.g) (still.chart '' (drum 100).wedge)) := by
  have msg : Ev ((r⁻¹ • d).1.msg = m) := by
    evt [hr, echo]
    change r⁻¹ • d.1.msg = _
    rw [echo, inv_smul_smul₀ hr.ne']
  evt [hr, (h.smul r⁻¹).read inv hs msg hm hy] with hr h
  intro z hz
  rw [Pi.smul_apply, ← h hz]
  change _ = r • still.dlab (r⁻¹ • d.1) z
  rw [dlab_scale, Pi.smul_apply, smul_inv_smul₀ hr.ne']

end Tangent

omit [Ladder] in
/-- Correct a periodic direction with small station acceleration to a
tangent, at corresponding small cost. -/
theorem station_correct (inv : Inversion) (hs : S.Ok) {a b : ℝ}
    (gap : a ≤ b - 0.0001) (ht : TraceSize S a d) (hp : Ev d.1.Periodic)
    (hacc : S.Force (fun _ => ε b) (still.dacc d.1)) :
    ∃ v : ℋ Sample, TraceSize S (b - 0.0001) v ∧
      Tangent S (ε a) (d + v) ∧ Ev ((d + v).1.msg = d.1.msg) := by
  obtain ⟨e, ⟨B, he⟩, hm, -, hf, hper⟩ := inv.right hs (.const (ε_pos b)) (Split.neg hacc)
  have per : Ev (Cyl.Periodic (-still.dacc d.1) Δ) :=
    (inv.periodic_dacc hs ht.small hp).mono fun h y => congrArg Neg.neg (h y)
  have hv : TraceSize S (b - 0.0001) (e, B) :=
    he.mono fun _ => by unfold ε slowLoss; dominance only
  refine ⟨_, hv, ⟨ht.add (hv.lower gap), per_add hp (per.mp hper), ?_⟩, ?_⟩
  · simp only [Set.EqOn, Ev.forall_iff, Ev.imp_iff]
    intro y hy
    evt [hf, hy, dacc_add (base_stationary hs) ht.charge hv.charge hy] with hf hy hadd
    refine hadd.self_of_nhds.trans ?_
    change still.dacc d.1 y + still.dacc e y = 0
    rw [hf hy, Pi.neg_apply, add_neg_cancel]
  · evt [hm]
    change d.1.msg + e.msg = _
    rw [hm, add_zero]

/-- Recover nonlinear lab difference by Taylor, even allowing a small
correction `d` in the station direction. -/
theorem Seat.result_at (h : Seat S x) (hz : Sky z)
    (g : ℋ TenF) (he : Ev (still.dlab ((x.1 - still) + d.1) =ᶠ[𝓝 z] g))
    (hd : TraceSize S 0.74 d) :
    K.g.Sym ⊤ (x.1.lab - station.g .inner - g) z (fun _ => S.R) (ε 0.72) := by
  have slip := h.start
  have r := (slip.test hd.charge hz .round).mono (t := ε 0.72) (by
    dsimp [Snap.cost, toll, ε]; dominance only)
  have d' := (slip.test hd.charge hz .slope).mono (t := ε 0.72) (by
    dsimp [Snap.cost, toll, ε]; dominance only)
  apply (r.sub d').congr
  have sum := dlab_add slip.left slip.step.charge hd.charge hz
  evt [he, sum, h.fixed, Climate.fw.trim, Climate.fw.lab] with he s hx ht hl
  change still.dlab ((x.1 - still) + d.1) =ᶠ[_] still.dlab (x.1 - still) + still.dlab d.1 at s
  change _ =ᶠ[_] x.1.trim.lab - still.trim.lab - still.dlab (x.1-still) - still.dlab d.1
  rw [hx, ht, hl, sub_sub (_ - _)]
  exact EventuallyEq.rfl.sub (he.symm.trans s)

omit [Ladder] [Climate] in
/-- Station acceleration residual of solution increment of order `ε 0.75`. -/
theorem Engines.dacc_error (g : Engines) {k : ℋ Knob} {x : ℋ Draft}
    (hk : GoodKnob k) (hx : Solution k x) :
    Error 0.75 (still.dacc (x - still)) := by
  have hr : Error 0.75 x.acc :=
    ((hx.solved 0.75).sub (g.feedback.size hk hx.toAdmits)).congr
      (.all <| add_sub_cancel_right _ _)
  have ha := (g.taylor.pair close_still le_rfl hx.close).acc_rem
  evrw [g.fixed hx.toAdmits, g.forward.trim] at ha
  exact ((hr.sub (g.taylor.still_acc _)).sub (ha.lower (by price only))).congr
    (.all <| sub_sub_cancel _ _)

/-- Lab prediction from gate message: use station correction and bridge. -/
theorem Engines.predict_lab (g : Engines) (h : Seat spool x) {k : ℋ Knob}
    (hk : GoodKnob k) (sol : Solution k x.1)
    {y : ℋ (Aug.Run cfg ℝ)}
    (hy : Ev (station.orbit.LinOrbit (0, readMail k.2, 0) y))
    (hz : Sky z) :
    K.g.Sym ⊤ (x.1.lab - station.g .inner - readGain • y.g) z (fun _ => RI) (ε 0.72) := by
  obtain ⟨v, hv, ht, hm⟩ := station_correct g.inv g.ok (by norm_num)
    h.near (per_sub sol.periodic g.forward.periodic) (g.dacc_error hk sol)
  have msg : Ev ((x - stationary + v).1.msg = readGain • readMail k.2) := by
    evt [hm, sol.msg] with hm msg
    rw [hm]
    change x.1.msg - station.profile = _
    rw [msg, msgOn, add_sub_cancel_left]
  have he := ht.read_scaled g.inv g.ok (ε_pos 0.65) msg (g.msg.valid.mono fun h => h k) hy
  refine h.result_at hz _ ?_ (hv.lower (by norm_num))
  evt [he, hz.station] with eq mem
  filter_upwards [mem] with _ hx using eq hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
