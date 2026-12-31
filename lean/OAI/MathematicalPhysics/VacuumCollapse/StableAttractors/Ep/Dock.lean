module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooring
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeNominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

/-!
# Nominal station journeys

Exact launch from comoving keys; seeds for chart sweeps using switch once;
nominal stamp bi-Lipschitz and readback germs for perturbed keys.
The pointwise (single current index) part of mooring.

* Setup: `Back` (background), `Lit` (adds a lens). Catalog formulas,
  launch normalization.
* Return to a perturbed bend, exactly. Cylinder trajectories,
  clock comparison, and leg readback for the launch (`Lit.reads`).
* Splice the clocks via exact launch, show stop buffers, assemble
  the schedule (`Lit.schedule`).
* Travel a little past stop; echo relations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Dock

set_option autoImplicit false

open scoped Accelerate

open Set Filter Topology Ribbon Kit Cyl
open Ray (Phase event dil)
open Moor hiding stamp

variable [Epoch]

/-- Constants standard within each epoch: `A` kit, `B` rims, `c` speed. -/
structure Constants where
  A : ℝ
  B : ℝ
  c : ℝ

/-- Pointwise context. -/
structure Back [Cur] (k : Constants) : Prop where
  atlas : Atlas k.A
  rim : RimAt k.B
  cpos : 0 < k.c
  winds : station.Winds
  good : Good 3 station.wide
  rate : station.v = rates
  charted : station.wideZoom.Charted
  regular (s : Side) : ∃ C, Ray.Regular (station.wide s) C
  periodic (s : Side) : Periodic (station.wide s) Δ
  δpos : 0 < design.δ
  large : 2 ≤ design.B
  geom : NominalGeometry
  speed (A : Rail) (s : Side) (t : ℝ) (z : Phase 3)
    (hx : rad (event t z) ≤ 1) (ho : s = .outer → 0 < rad (event t z)) (hn : z.2 ≠ 0) :
    (A.sweep s).speed A.nominal t z ∈ Icc k.c k.c⁻¹
  early : -(Real.log K.val)^2 ≤ -4

/-- Context tied to one lens. -/
structure Lit [Cur] (k : Constants) (i : Lens) : Prop extends Back k where
  ok : i.Ok

open Ray (flow Flows)
open Ribbon.Launch

section
open scoped Est Price
variable [Cur] {k : Constants} {i : Lens}

/-- The cylinder event, argument = cylinder time. -/
abbrev evtAt (i : Lens) (s : Side) (t : ℝ) := event t (i.line s t)

/-! ## Catalog identifications -/

lemma start_base (i : Lens) :
    start i (factor i) (base i) = (rail i).key := by
  change _ = (survey i).key
  rw [survey_eq]
  rfl

lemma mast_eq (i : Lens) : (rail i).mast = -4 := by
  change (survey i).mast = _
  rw [survey_eq]
  rfl

lemma hi_eq (i : Lens) : (album i).hi = (Cast.rule i).stop 98 - i.t := by
  change (survey i).hi = _
  rw [survey_eq]
  rfl

lemma xhi_eq (i : Lens) : (xAlbum i).hi = stamp i .outer i.stop := by
  change (survey i).xHi = _
  rw [survey_eq]

lemma line_eq (i : Lens) (t : ℝ) :
    (rail i).line t = (rail i).nominal.E t (rail i).key + (album i).offset := by
  unfold rail
  rw [survey_eq]
  rfl

/-! ## Lens facts -/

lemma not_printing (i : Lens) : ¬ (Cast.rule i).Printing := by
  rintro ⟨_, _, e, _⟩; cases e

/-- Absolute launch time. -/
def low (i : Lens) := i.t + (album i).s.lo

namespace Lit
variable (h : Lit k i)
include h

lemma placed : i.Placed k.A := h.atlas.lens h.ok

lemma flight : (Cast.rule i).Flight k.A := h.atlas.flight h.ok

lemma run :
    Passage.Run station.wide (station.H .inner) station.wideZoom design i.t i.z :=
  h.flight.run (not_printing i)

lemma unit : Ray.freq i.z = 1 := h.flight.unit

lemma escape : Exits station.wide i.t i.z ∧ i.finish ≤ i.t + design.B :=
  h.flight.knot.escape h.unit (congrArg X.tail h.flight.launch)

lemma exits : Exits station.wide i.t i.z := h.escape.1

lemma finish_lt : i.t < i.finish := h.exits.lt

lemma innerStop : (Cast.rule i).Exit 98 k.A := h.flight.exit (levN 98)

lemma work98 {t : ℝ} (ht : t ≤ (album i).hi+i.t) : evtAt i .inner t ∈ work 98 :=
  (h.innerStop.work_iff _).mpr (by rwa [hi_eq, sub_add_cancel] at ht)

lemma hi_bound : k.A⁻¹ ≤ (album i).hi := by
  rw [hi_eq, le_sub_iff_add_le']
  exact h.innerStop.start

lemma hi_pos : 0 < (album i).hi := by
  price only [h.atlas.pos, h.hi_bound]

lemma launch_rad : len i.z.1 ≤ 0.3 := by
  have hw := h.work98 (t := i.t) (by price only [h.hi_pos])
  have hs : rad (evtAt i .inner i.t) ≤ 0.3 := (h.rim.work _ (levN 98)).small hw
  unfold evtAt Lens.line at hs
  rw [through, Ray.flow_self] at hs
  exact hs

/-! ### Normalization and key bounds -/

lemma sample (t : ℝ) (ht : t ≤ i.t) :
    ‖(Cast.rule i).sample t‖ ≤ k.A ∧
    ((Cast.rule i).sample t).2 0 ≤ -k.A⁻¹ := by
  obtain ⟨a, b⟩ := h.flight.compact (not_printing i) (ht.trans h.finish_lt.le)
  exact ⟨a, b ((h.flight.past t ht).trans (by price only [h.δpos]))⟩

lemma low_le : low i ≤ i.t :=
  add_le_of_nonpos_right (h.early.trans (by price))

lemma factor_bounds : factor i ∈ Icc k.A⁻¹ k.A := by
  have hs := h.sample (low i) h.low_le
  change (-((Cast.rule i).sample (low i)).2 0)⁻¹ ∈ _
  have hl : |((Cast.rule i).sample (low i)).2 0| ≤ k.A :=
    (show _ ≤ ‖_‖ from norm_le_pi_norm ((Cast.rule i).sample (low i)).2 0).trans
      ((le_max_right ..).trans hs.1)
  price only [h.atlas.pos, hs.2, hl]

lemma label_le : ‖(Cast.rule i).y‖ ≤ k.A := by
  have hp := h.run.basin.tendsto i.t
  have hu : ‖station.wideZoom.label i.t i.t i.z‖ ≤ k.A := by
    refine le_of_tendsto hp.norm ?_
    filter_upwards [eventually_le_atBot i.t] with t ht
    exact (h.sample _ ht).1
  exact (X.norm_tail_le _).trans ((le_max_left ..).trans hu)

lemma factor_pos : 0 < factor i :=
  (inv_pos.mpr h.atlas.pos).trans_le h.factor_bounds.1

lemma scaled_sample (t : ℝ) (ht : t ≤ i.t) :
    let z := dil (factor i) ((Cast.rule i).sample t)
    ‖z‖ ≤ k.A + k.A^2 ∧ z.2 0 ≤ -(k.A⁻¹^2) := by
  let v := (Cast.rule i).sample t
  have hs : ‖v‖ ≤ k.A ∧ v.2 0 ≤ -k.A⁻¹ := h.sample t ht
  have hp : ‖v.2‖ ≤ k.A := (le_max_right ..).trans hs.1
  have hx : ‖v.1‖ ≤ k.A := (le_max_left ..).trans hs.1
  change max ‖v.1‖ ‖factor i • v.2‖ ≤ _ ∧ factor i * v.2 0 ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.factor_pos]
  refine ⟨max_le (hx.trans (le_add_of_nonneg_right (sq_nonneg _))) ?_, ?_⟩
  · rw [sq]
    exact (mul_le_mul h.factor_bounds.2 hp (norm_nonneg _) h.atlas.pos.le).trans
      (le_add_of_nonneg_left h.atlas.pos.le)
  · price only [hs.2, h.factor_bounds.1, h.atlas.pos]

lemma key_le : ‖(rail i).key‖ ≤ k.A + k.A^2 := by
  rw [← start_base]
  exact (h.scaled_sample (low i) h.low_le).1

lemma key_coord : (rail i).key.2 0 = -1 := by
  rw [← start_base]
  have hs := (h.sample (low i) h.low_le).2
  change (-((Cast.rule i).sample (low i)).2 0)⁻¹ * ((Cast.rule i).sample (low i)).2 0 = _
  price only [hs, h.atlas.pos]

end Lit

/-! ## Deep launch from nearby roots -/

/-- Inner cylinder time of the entry seam (radius 0.5). -/
def gate (p : Root) := rimTime station.wide 0.5 p.1 p.2

def throughI (p : Root) (t : ℝ) := flow stationI 0 p.1 t p.2

variable {p : Root} {f t : ℝ}

/-- Certificate that the perturbed ray, launched from the comoving key
`start i f p`, is run successfully to inner cylinder time `t`. Includes exact
formulas in comoving variables (`zed`) and in master variables (`state`).
Used up to `gate p`, where mixed time is still just centered inner time. -/
structure FromDeep (i : Lens) (p : Root) (f t : ℝ) : Prop where
  deep : (rail i).nominal.Deep (t-i.t) (start i f p)
  zed : (rail i).nominal.Z (t-i.t) (start i f p) =
    dil f (station.wideZoom.sample i.t p.1 p.2 t)
  state : (rail i).nominal.state (t-i.t) (start i f p) =
    ((rail i).sweep .inner).push t (dil f (throughI p t))

/-- A segment going toward the interior can't stay in (or reach) the overlap
if its elapsed time exceeds its initial radial excess. -/
lemma Back.below (h : Back k) {s : Side} {z : Phase 3} {a b : ℝ}
    (step : 0 ≤ s.sign * (b-a)) (seg : Ray.Segment (station.wide s) a b z (tube 1))
    (hz : len z.1 < 0.5 + |b-a|) :
    len (flow (station.wide s) 0 a b z).1 < 0.5 := by
  by_contra! ge
  exact hz.not_ge ((add_le_add_left ge _).trans (h.good.over_segment step seg ge).2)

lemma Back.flows (h : Back k) (s : Side) {z : Phase 3} (hz : z.2 ≠ 0) (a b : ℝ) :
    Flows (station.wide s) 0 a b z := by
  obtain ⟨_, hr⟩ := h.regular s
  exact hr.flows _ _ hz

namespace Lit
variable (h : Lit k i)
include h

/-- Exact launch by nominal comparison. Assumes we're staying within radius 0.5. -/
lemma from_deep (hn : p.2.2 ≠ 0) (hf : 0 < f)
    (hr : ∀ v ∈ uIcc (low i) t, len (throughI p v).1 ≤ 0.5) :
    FromDeep i p f t := by
  let a := low i
  let z := dil f (throughI p a)
  have flows := h.flows .inner hn p.1
  have runs (u) := (flows a).change (flows u)
  have next (u) : flow (station.wide .inner) 0 a u z = dil f (throughI p u) :=
    ((runs u).flow_dil hf).trans (congrArg _ ((flows a).flow_change (flows u)))
  have jump := h.geom.from_zoom (rail i) a t z (add_comm ..)
    ((runs t).to_dil hf) (by
      intro u hu
      rw [next]
      exact lt_of_le_of_lt (hr u hu) (by price))
  rw [next, Wedge.Zoom.read_dil, Wedge.Zoom.read_dil] at jump
  exact ⟨jump.1, jump.2.1, jump.2.2⟩

lemma from_deep_at (hn : p.2.2 ≠ 0) (hr : len p.2.1 < 0.5)
    (he : low i ≤ p.1) (hf : 0 < f) : FromDeep i p f p.1 := by
  refine h.from_deep hn hf ?_
  intro v hv
  have sign : 0 ≤ Side.inner.sign * (v-p.1) := by
    rw [uIcc_of_le he] at hv
    rw [Side.sign]; price only [hv.2]
  have hb : p.2.1 ∈ ball 1 := hr.le.trans (by price)
  have seg := (h.good.side .inner).segment (by decide) hn hb sign
  exact (h.below sign seg (hr.trans_le (le_add_of_nonneg_right (abs_nonneg _)))).le

end Lit

lemma push_dil (s : Side) (t : ℝ) (z : Phase 3) (hf : 0 < f) :
    ((rail i).sweep s).push t (dil f z) = dil f (((rail i).sweep s).push t z) := by
  have e : Ray.momentum ((rail i).sweep s).H 0 t (dil f z) =
      f • Ray.momentum ((rail i).sweep s).H 0 t z := by
    simpa only [mul_zero] using!
      Ray.cov_dil (((rail i).sweep s).H (event t z)) 0 hf.le z.2
  dsimp only [Sweep.push]
  rw [e, Mat.mv_smul]
  rfl

lemma push_inner (p : Root) (hf : 0 < f) :
    ((rail i).sweep .inner).push p.1 (dil f p.2) =
      (offsetPt i (event p.1 p.2), f • Ray.momentum stationI 0 p.1 p.2) := by
  have jac_id' (x) : jac ((rail i).sweep .inner).F x = Mat.one 4 := by
    rw [← jac_id x]
    unfold jac
    rw [show ((rail i).sweep .inner).F = (fun x => id x - (rail i).c.offset) from rfl]
    rw [fderiv_sub_const]
  rw [push_dil _ _ _ hf]
  dsimp only [Sweep.push]
  rw [jac_id', Mat.inv_one, Mat.tp_one, Mat.one_mv]
  rfl

lemma Lit.return_leg (h : Lit k i) (hp : ‖p - base i‖ < 0.01) (hf : 0 < f) :
    FromDeep i p f p.1 := by
  have ht : ‖p.1 - i.t‖ < 0.01 := (le_max_left ..).trans_lt hp
  have hz : ‖p.2 - i.z‖ < 0.01 := (le_max_right ..).trans_lt hp
  have lip (x y : X 3) (hd : ‖x-y‖ < 0.01) : |len x - len y| < 0.03 := by
    refine ((abs_len_sub_len_le ..).trans (len_le_double _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_left hd (by price)).trans (by price)
  have hfreq : len i.z.2 = 1 := h.unit
  apply h.from_deep_at _ _ _ hf
  · rw [← len_pos]
    price only [hfreq, lip p.2.2 i.z.2 ((le_max_right ..).trans_lt hz)]
  · price only [h.launch_rad, lip p.2.1 i.z.1 ((le_max_left ..).trans_lt hz)]
  · have hlo : (album i).s.lo ≤ -4 := h.early
    unfold low
    rw [Real.norm_eq_abs] at ht
    price only [ht, hlo]

/-- Return exactly to the perturbed bend (germ; uniform ball). -/
lemma Lit.returns_small (h : Lit k i) (p : Root) (hp : ‖p - base i‖ < 0.01)
    (f : ℝ) (hf : 0 < f) : Return i p f := by
  dsimp only [Return]
  have ball : ∀ᶠ q in 𝓝 p, ‖q - base i‖ < 0.01 :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds hp)
  filter_upwards [ball] with q hq
  have hs := h.return_leg hq hf
  refine ⟨hs.deep, hs.state.trans ?_⟩
  rw [throughI, Ray.flow_self]
  exact push_inner q hf

/-! For germ trips we can exploit the known exits of nearby rays. -/

structure Rooted (i : Lens) (p : Root) : Prop where
  exits : Exits station.wide p.1 p.2
  to_gate : i.t ≤ gate p

omit [Epoch] [Cur] in
lemma half : (0.5 : ℝ) ∈ Icc 0.5 1 := by price

lemma Rooted.nz (r : Rooted i p) : p.2.2 ≠ 0 :=
  Ray.freq_pos.mp (by simpa only [Ray.flow_self] using
    (r.exits.seg.flows.mono left_mem_uIcc).freq_pos)

namespace Lit
variable (h : Lit k i)
include h

lemma rooted : ∀ᶠ p in 𝓝 (base i), Rooted i p := by
  filter_upwards [h.exits.eventually h.good,
    (h.exits.reg_rim h.good half).continuousAt.eventually
      (lt_mem_nhds (h.exits.rimTime_mem h.good half).1)]
    with p he hg
  exact ⟨he, le_of_lt hg⟩

lemma root : Rooted i (base i) := h.rooted.self_of_nhds

lemma gate_mem (r : Rooted i p) :
    gate p ∈ Ioc p.1 (endTime station.wide p.1 p.2) :=
  r.exits.rimTime_mem h.good half

lemma gate_eq (r : Rooted i p) : len (throughI p (gate p)).1 = 0.5 :=
  (r.exits.len_eq_iff h.good half (h.gate_mem r).2).mpr rfl

lemma gate_le (r : Rooted i p) (ht : t ≤ gate p) : len (throughI p t).1 ≤ 0.5 := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact (h.gate_eq r).le
  · exact ((r.exits.len_lt_iff h.good half (ht.trans (h.gate_mem r).2)).mpr ht').le

lemma from_deep_gate (r : Rooted i p) (ht : t ≤ gate p) :
    FromDeep i p (factor i) t := by
  refine h.from_deep r.nz h.factor_pos fun v hv => h.gate_le r (hv.2.trans ?_)
  exact sup_le (h.low_le.trans r.to_gate) ht

end Lit

/-! ## Seeding legs in the individual cylinders

Inner leg based at the root; outer leg based at the radius seam (.5→1).
Both start in launch via from_deep comparison. -/

/-- Cylinder time of the seed. -/
def anchor : Side → Root → ℝ
  | .inner => fun p => p.1
  | .outer => fun p => birth station.wide p.1 p.2

/-- Centered mixed clock reading at the seed. -/
def zeroTime (i : Lens) : Side → Root → ℝ
  | .inner => fun p => p.1 - i.t
  | .outer => fun p => gate p - i.t

def seed : Side → Root → Phase 3
  | .inner => fun p => p.2
  | .outer => fun p => newborn station.wide p.1 p.2

/-- Seed with normalized momentum scale. -/
def dataAt (i : Lens) (s : Side) (p : Root) : Phase 3 := dil (factor i) (seed s p)

/-- Measure mixed time on the perturbed cylinder trajectory. -/
def seedStamp (i : Lens) (s : Side) (p : Root) (t : ℝ) : ℝ :=
  ((rail i).sweep s).stamp (rail i).nominal (zeroTime i s p)
    (anchor s p) t (dataAt i s p)

/-- Leg for sweeping the ray in a given cylinder: from seed to cylinder time `t`. -/
def Travel (i : Lens) (s : Side) (p : Root) (t : ℝ) : Prop :=
  ((rail i).sweep s).Leg (rail i).nominal (zeroTime i s p) (start i (factor i) p)
    (anchor s p) t (dataAt i s p)

lemma through_eq (p : Root) (s : Side) (t : ℝ) :
    flow (station.wide s) 0 (anchor s p) t (seed s p) =
      through station.wide s p.1 t p.2 := by cases s <;> rfl

namespace Lit
variable (h : Lit k i)
include h

/-- Both seeds are realized by the master launch. Outer: switch once at `gate p`. -/
lemma seed_state (s : Side) (r : Rooted i p) :
    (rail i).nominal.Runs (zeroTime i s p) (start i (factor i) p) ∧
    ((rail i).sweep s).push (anchor s p) (dataAt i s p) =
      (rail i).nominal.state (zeroTime i s p) (start i (factor i) p) := by
  cases s with
  | inner =>
    have ht := h.from_deep_gate r (h.gate_mem r).1.le
    refine ⟨ht.deep.runs, ?_⟩
    rw [zeroTime, ht.state, throughI, Ray.flow_self]
    rfl
  | outer =>
    have ht := h.from_deep_gate r le_rfl
    refine ⟨ht.deep.runs, ?_⟩
    rw [zeroTime, ht.state, dataAt, push_dil _ _ _ h.factor_pos, push_dil _ _ _ h.factor_pos]
    have he : rad (event (gate p) (throughI p (gate p))) = 0.5 := h.gate_eq r
    have pc := h.geom.push_cross (rail i) .inner (gate p) (throughI p (gate p))
      (by rw [over_mem, he]; price)
      (Ray.freq_pos.mp (h.flows _ r.nz _ _).freq_pos)
    rw [cross_time, Cyl.r, he] at pc
    exact congrArg _ pc

lemma seed_nz (s : Side) (r : Rooted i p) : (seed s p).2 ≠ 0 := by
  cases s with
  | inner => exact r.nz
  | outer =>
    have hb : Window station.wide .outer p.1 (anchor .outer p) p.2 := le_rfl
    have h0 := r.exits.freq_pos h.good hb
    rw [← through_eq p, Ray.flow_self] at h0
    exact Ray.freq_pos.mp h0

lemma flow_eq (s : Side) (r : Rooted i p) (t : ℝ) :
    flow ((rail i).sweep s).H 0 (anchor s p) t (dataAt i s p) =
      dil (factor i) (through station.wide s p.1 t p.2) := by
  rw [← through_eq p]
  exact (h.flows s (h.seed_nz s r) _ _).flow_dil h.factor_pos

/-! ### Nearby travel -/

lemma reg_tick (s : Side) : CAt 1 (zeroTime i s) (base i) := by
  have hr : CAt 2 gate (base i) := h.exits.reg_rim h.good half
  cases s <;> dsimp only [zeroTime] <;> est

lemma reg_anchor (s : Side) : CAt 1 (anchor s) (base i) := by
  cases s with
  | inner => exact contDiffAt_fst
  | outer => exact (h.exits.reg_birth h.good).lower (by decide)

lemma reg_data (s : Side) : CAt 1 (dataAt i s) (base i) := by
  have hs : CAt 1 (seed s) (base i) := by
    cases s with
    | inner => exact contDiffAt_snd
    | outer => exact (h.exits.reg_newborn h.good).lower (by decide)
  unfold dataAt Ray.dil
  est

lemma reg_start : CAt 1 (start i (factor i)) (base i) := by
  have hsm := h.charted.sample_reg (h.flows .inner h.root.nz i.t (low i)) i.t
  have hs : CAt 1 (fun p : Root => station.wideZoom.sample i.t p.1 p.2
      (i.t + (album i).s.lo)) (base i) :=
    CAt.chain (f := fun p : Root => (low i, i.t, p)) hsm (by est)
  unfold start Ray.dil
  est

lemma near {s : Side} (ht : Travel i s (base i) t) :
    ∀ᶠ q : Root × ℝ in 𝓝 (base i, t), Travel i s q.1 q.2 := by
  have hc : CAt 1
      (fun q : Root × ℝ => ((zeroTime i s q.1, start i (factor i) q.1),
        anchor s q.1, q.2, dataAt i s q.1))
      (base i, t) := by
    est [h.reg_tick s, h.reg_start, h.reg_anchor s, h.reg_data s]
  unfold Travel at ht
  filter_upwards [hc.continuousAt.eventually ht.eventually,
    continuous_fst.continuousAt.eventually h.rooted]
    with q hq hr
  exact hq (h.seed_state s hr).2

end Lit

/-! ## Master event coordinates and Lipschitz bounds -/

/-- Read either chart in master (on the outer chart used at radius in (0,1.5)). -/
def master : Side → X 4 → X 4
  | .inner => id
  | .outer => cross .outer

omit [Epoch] [Cur] in
lemma read_master (s : Side) (x : X 4) (hx : s = .outer → rad x ∈ Ioo 0 1.5) :
    readCylinder s (master s x) = x := by
  cases s
  · rfl
  · exact cross_cross (s := .outer) (hx rfl)

omit [Epoch] [Cur] in
lemma rad_lip (x y : X 4) : |rad x - rad y| ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  refine (abs_len_sub_len_le _ _).trans ?_
  rw [← X.tail_sub]
  exact (len_le_double _).trans
    (mul_le_mul_of_nonneg_left (X.norm_tail_le _) (by price))

omit [Epoch] [Cur] in
lemma cross_lip (s : Side) {x y : X 4}
    (hx : rad x ∈ Icc 0.1 1.5) (hy : rad y ∈ Icc 0.1 1.5) :
    dist (cross s x) (cross s y) ≤ 1000 * dist x y := by
  have hl := rad_lip x y
  unfold cross
  rw [dist_eq_norm, ← X.cons_sub, X.norm_cons]
  refine max_le ?_ ?_
  · have ha : |x 0 - y 0| ≤ dist x y := by rw [dist_eq_norm]; exact norm_le_pi_norm (x-y) 0
    rw [Real.norm_eq_abs]
    cases s <;> rw [Cyl.r, Cyl.r] <;> price! only [hl, ha]
  · let a := (1.5 - rad x) / rad x
    let b := (1.5 - rad y) / rad y
    change ‖a • _ - b • _‖ ≤ _
    rw [← dist_eq_norm]
    have al : |a| ≤ 15 := by unfold a; price only [hx]
    have eq : (a-b) * rad y = -(1+a) * (rad x - rad y) := by
      have ea : a * rad x = _ := div_mul_cancel₀ _ (by price only [hx])
      have eb : b * rad y = _ := div_mul_cancel₀ _ (by price only [hy])
      linear_combination ea - eb
    calc
      _ ≤ dist (a • x.tail) (a • y.tail) + dist (a • y.tail) (b • y.tail) := dist_triangle ..
      _ ≤ 15 * dist x y + |a-b| * rad y := by
        apply add_le_add
        · rw [dist_smul₀, Real.norm_eq_abs, dist_eq_norm, ← X.tail_sub, dist_eq_norm]
          exact mul_le_mul al (X.norm_tail_le _) (norm_nonneg _) (by price)
        · refine (dist_pair_smul ..).trans ?_
          rw [dist_zero_right, Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (norm_le_len _) (abs_nonneg _)
      _ ≤ 15 * dist x y + 16 * (2 * dist x y) := by
        rw [← abs_of_nonneg (show 0 ≤ rad y from len_nonneg _), ← abs_mul, eq, abs_mul]
        exact add_le_add le_rfl (mul_le_mul (by price only [al]) hl (abs_nonneg _) (by price))
      _ ≤ _ := by price only [dist_nonneg (x := x) (y := y)]

omit [Epoch] [Cur] in
lemma master_lip (s : Side) {x y : X 4} (hx : s = .outer → rad x ∈ Icc 0.1 1)
    (hy : s = .outer → rad y ∈ Icc 0.1 1) :
    dist (master s x) (master s y) ≤ 1000 * dist x y := by
  cases s with
  | inner =>
    change dist x y ≤ _
    price only [dist_nonneg (x := x) (y := y)]
  | outer => exact cross_lip _ (by price only [hx rfl]) (by price only [hy rfl])

/-! ## Chart time windows (with a small standard extension in the outer chart) -/

def Constants.L (k : Constants) := 1 + k.A

def Constants.buffer (k : Constants) := (100*k.L)⁻¹

/-- Time domain for travel. Contains `lineTimes`; adds a buffer after stop. -/
def times (k : Constants) (i : Lens) : Side → Set ℝ
  | .inner => Iic i.finish
  | .outer => Icc i.entry (i.stop+k.buffer)

variable {s : Side}

lemma cyl_window (ht : t ∈ times k i s) :
    Window station.wide s i.t t i.z := by
  cases s
  · exact ht
  · exact ht.1

lemma times_ord : (times k i s).OrdConnected := by
  cases s
  · exact ordConnected_Iic
  · exact ordConnected_Icc

lemma Back.Lpos (h : Back k) : 1 ≤ k.L := by
  unfold Constants.L
  price only [h.atlas.pos]

lemma Back.buffer (h : Back k) : 0 < k.buffer := by
  unfold Constants.buffer
  price only [h.Lpos]

lemma Back.times_sub (h : Back k) : i.lineTimes s ⊆ times k i s := by
  cases s
  · exact subset_rfl
  · exact Icc_subset_Icc_right (by price only [h.buffer])

namespace Lit
variable (h : Lit k i)
include h

lemma entry_mem : i.entry ∈ i.lineTimes .outer := ⟨le_rfl, h.placed.after.le⟩

lemma stop_mem : i.stop ∈ i.lineTimes .outer := ⟨h.placed.after.le, le_rfl⟩

lemma anchor_mem : anchor s (base i) ∈ times k i s := by
  cases s
  · exact h.finish_lt.le
  · exact h.times_sub h.entry_mem

lemma paths (ht : t ∈ times k i s) :
    uIcc (anchor s (base i)) t ⊆ times k i s :=
  times_ord.uIcc_subset h.anchor_mem ht

lemma event_lip (s : Side) (t u : ℝ) :
    dist (evtAt i s t) (evtAt i s u) ≤ k.L * dist t u := by
  unfold evtAt Ray.event
  rw [dist_eq_norm, ← X.cons_sub, X.norm_cons]
  refine max_le ?_ ?_
  · rw [← dist_eq_norm]
    price only [dist_nonneg (x := t) (y := u), h.Lpos]
  · have hp := (h.placed.trace s).lip u t
    refine le_trans ?_ (hp.trans ?_)
    · exact le_max_left _ _
    · unfold Constants.L
      price only [dist_nonneg (x := t) (y := u)]

lemma radius_lip (s : Side) (t u : ℝ) :
    |rad (evtAt i s t) - rad (evtAt i s u)| ≤ 2 * k.L * |t-u| := by
  refine (rad_lip ..).trans ?_
  rw [← Real.dist_eq]
  price only [h.event_lip s t u]

lemma outer_info (ht : t ∈ i.lineTimes .outer) :
    |t+i.t| ≤ design.B ∧ 0.2 < rad (evtAt i .outer t) := by
  obtain ⟨v, le_v, aim⟩ := h.placed.aimed
  have a := aim.outer t ⟨ht.1, ht.2.trans le_v⟩
  exact ⟨a.1, a.2.1⟩

lemma radius (ht : t ∈ times k i s) :
    rad (evtAt i s t) ≤ 1 := h.exits.mem h.good (cyl_window ht)

lemma outer_rad (ht : t ∈ times k i .outer) :
    rad (evtAt i .outer t) ∈ Icc 0.1 1 := by
  refine ⟨?_, h.radius ht⟩
  rcases le_total t i.stop with ht' | ht'
  · exact le_trans (by price) (h.outer_info ⟨ht.1, ht'⟩).2.le
  · have hu := ht.2
    unfold Constants.buffer at hu
    price only [ht', hu, h.Lpos, h.radius_lip .outer t i.stop, (h.outer_info h.stop_mem).2]

lemma outer_pos (ht : t ∈ times k i s) :
    s = .outer → 0 < rad (evtAt i s t) := by
  rintro rfl; price only [h.outer_rad ht]

/-- We have sweeping legs for all these times. -/
lemma travel (ht : t ∈ times k i s) :
    Travel i s (base i) t where
  runs := (h.seed_state s h.root).1
  flows := (h.flows s (h.seed_nz s h.root) _ _).to_dil h.factor_pos
  start := (h.seed_state s h.root).2
  reg v hv := by
    rw [h.flow_eq s h.root v]
    exact h.geom.sweep _ _ _ (h.radius (h.paths ht hv)) (h.outer_pos (h.paths ht hv))

/-! ## Clock comparison -/

lemma speed_eq (ht : t ∈ times k i s) :
    ((rail i).sweep s).speed (rail i).nominal t
      (flow ((rail i).sweep s).H 0 (anchor s (base i)) t (dataAt i s (base i))) =
        Moor.speed i s t := by
  rw [h.flow_eq _ h.root, h.geom.speed]
  · rw [Ray.rhs_dil _ h.factor_pos]; rfl
  · exact h.radius ht
  · exact h.outer_pos ht

lemma speed_bounds (ht : t ∈ times k i s) :
    Moor.speed i s t ∈ Icc k.c k.c⁻¹ := by
  have sp := h.speed (rail i) s t (i.line s t) (h.radius ht) (h.outer_pos ht)
    ((h.placed.trace _).ne _)
  rw [h.geom.speed _ _ _ _ (h.radius ht) (h.outer_pos ht)] at sp
  exact sp

lemma seed_deriv (ht : t ∈ times k i s) :
    HasDerivAt (seedStamp i s (base i)) (Moor.speed i s t) t := by
  rw [← h.speed_eq ht]
  exact Sweep.Leg.deriv (h.travel ht)

/-- On the nominal leg, mixed time from the seed agrees with catalog stamp. -/
lemma stamp_at (ht : t ∈ times k i s) :
    seedStamp i s (base i) t = stamp i s t := by
  have e : seedStamp i s (base i) t =
      zeroTime i s (base i) + ∫ u in anchor s (base i)..t, Moor.speed i s u :=
    congrArg _ (intervalIntegral.integral_congr (fun u hu => h.speed_eq (h.paths ht hu)))
  rw [e, stamp_eq]
  cases s with
  | inner =>
    change i.t-i.t + _ = _
    rw [sub_self, zero_add]
    rfl
  | outer =>
    rw [Moor.stamp]
    rw [show (0.5 - i.entry) = gate (base i) from sub_sub_cancel _ _]
    rfl

lemma clock_cont (s : Side) : ContinuousOn (stamp i s) (times k i s) :=
  (show ContinuousOn (seedStamp i s (base i)) (times k i s) from
    fun _ ht => (h.seed_deriv ht).continuousAt.continuousWithinAt).congr
      (fun _ ht => (h.stamp_at ht).symm)

variable {u : ℝ}

lemma increasing (ht : t ∈ times k i s) (hu : u ∈ times k i s) (hle : t ≤ u) :
    stamp i s u - stamp i s t ∈ Icc (k.c * (u-t)) (k.c⁻¹ * (u-t)) := by
  have sub := times_ord.uIcc_subset ht hu
  obtain ⟨a, ha, e⟩ := mvt_uIcc fun _ hv => h.seed_deriv (sub hv)
  rw [← h.stamp_at ht, ← h.stamp_at hu, e]
  price only [hle, h.speed_bounds (sub ha)]

lemma mono : MonotoneOn (stamp i s) (times k i s) := by
  intro _ ht _ hu le
  price only [le, h.cpos, (h.increasing ht hu le).1]

lemma clock_onto (ht : t ∈ times k i s) (hu : u ∈ times k i s) (hle : t ≤ u) :
    Icc (stamp i s t) (stamp i s u) ⊆ stamp i s '' Icc t u :=
  intermediate_value_Icc hle ((h.clock_cont s).mono (times_ord.out ht hu))

lemma speed_early (ht : t ≤ gate (base i)) : Moor.speed i .inner t = 1 := by
  have hr : rad (evtAt i .inner t) ≤ 0.75 := (h.gate_le h.root ht).trans (by price)
  dsimp only [Moor.speed]
  rw [mix_inner hr]
  simp [dtCov, Ray.event]

lemma stamp_early (ht : t ≤ gate (base i)) : stamp i .inner t = t - i.t := by
  rw [stamp_eq, Moor.stamp, intervalIntegral.integral_congr
    (g := fun _ => (1:ℝ)) (fun _ hv => h.speed_early
      (hv.2.trans (sup_le h.root.to_gate ht))),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

end Lit

lemma stamp_entry (i : Lens) : stamp i .outer i.entry = gate (base i) - i.t := by
  rw [stamp_eq, Moor.stamp, intervalIntegral.integral_same, add_zero,
    show (0.5 - i.entry) = gate (base i) from sub_sub_cancel _ _]

/-! ## Travel reads the chart event in master -/

namespace Lit
variable (h : Lit k i)
include h

/-- We land on the nominal master launch (even from perturbed bends). -/
lemma trace_master (r : Rooted i p) (ht : Travel i s p t) :
    (rail i).nominal.E (seedStamp i s p t) (start i (factor i) p) + (album i).offset =
    master s (event t (through station.wide s p.1 t p.2)) := by
  unfold Launch.E seedStamp
  rw [(Sweep.Leg.follow ht).2, h.flow_eq _ r]
  cases s <;> exact sub_add_cancel _ _

/-- Both cylinder views of the ruling recover the master line at common stamp. -/
lemma track_master (ht : t ∈ times k i s) :
    (rail i).line (stamp i s t) = master s (evtAt i s t) := by
  rw [line_eq, ← start_base, ← h.stamp_at ht]
  exact h.trace_master h.root (h.travel ht)

lemma runs (ht : t ∈ times k i s) :
    (rail i).nominal.Runs (stamp i s t) (rail i).key := by
  rw [← start_base, ← h.stamp_at ht]
  exact (Sweep.Leg.follow (h.travel ht)).1

lemma in_domain (ht : t ∈ times k i s) (hs : s = .outer) :
    rad (evtAt i s t) ∈ Ioo 0 1.5 :=
  ⟨h.outer_pos ht hs, (h.radius ht).trans_lt (by price)⟩

lemma read_track (ht : t ∈ times k i s) :
    readCylinder s ((rail i).line (stamp i s t)) = evtAt i s t := by
  rw [h.track_master ht]
  exact read_master _ _ (h.in_domain ht)

lemma through_near (ht : t ∈ times k i s) :
    ∀ᶠ q : Root × ℝ in 𝓝 (base i, t), s = .outer →
      rad (event q.2 (through station.wide s q.1.1 q.2 q.1.2)) ∈ Ioo 0 1.5 := by
  by_cases hs : s = .outer
  · have hc := h.exits.reg h.good (cyl_window ht)
    have hq : CAt 1 (fun q : Root × ℝ => through station.wide s q.1.1 q.2 q.1.2) (base i, t) :=
      CAt.chain (f := fun q => (q.1.1, q.2, q.1.2)) (x := (base i, t)) (k := 1)
        (hc.lower (by decide)) (by est)
    have hr := continuous_len.continuousAt.comp hq.continuousAt.fst
    filter_upwards [hr.eventually (isOpen_Ioo.mem_nhds (h.in_domain ht hs))] with q hr _
    exact hr
  · exact Eventually.of_forall fun _ hus => (hs hus).elim

/-- Thus exact cylinder readback also for perturbed bends, with smooth stamp germ. -/
lemma reads (ht : t ∈ times k i s) : ∃ d, Reads i s t d k.c⁻¹ := by
  refine ⟨fun q => seedStamp i s q.1 q.2, ?_, h.stamp_at ht, ?_, ?_⟩
  · have hr := Sweep.Leg.reg_stamp (h.travel ht)
    exact CAt.chain (x := (base i, t))
      (f := fun q => (zeroTime i s q.1, anchor s q.1, q.2, dataAt i s q.1))
      hr (by est [h.reg_tick s, h.reg_anchor s, h.reg_data s])
  · change deriv (seedStamp i s (base i)) t ∈ Ioc 0 k.c⁻¹
    rw [(h.seed_deriv ht).deriv]
    obtain ⟨hl, hu⟩ := h.speed_bounds ht
    exact ⟨h.cpos.trans_le hl, hu⟩
  · filter_upwards [continuous_fst.continuousAt.eventually h.rooted,
      h.near (h.travel ht), h.through_near ht] with q r ht hr
    dsimp only
    refine ⟨(Sweep.Leg.follow ht).1, ?_⟩
    rw [h.trace_master r ht]
    exact read_master _ _ hr

end Lit

/-! ## Splicing the clocks

The clock images meet since birth has a common stamp. For any two chart times
at equal stamp the Master event agrees by exact launch. Comparing radii already
gives the complete covering statement. -/

/-- Stamp at birth. -/
def seam (i : Lens) := gate (base i) - i.t

/-- Final inner stamp. -/
def finalInner (i : Lens) := stamp i .inner i.finish

/-- Uniform schedule constant. -/
def Constants.C (k : Constants) := 1000 * k.L * k.c⁻¹

lemma Back.Cpos (h : Back k) : 0 < k.C := by
  unfold Constants.C
  price only [h.Lpos, h.cpos]

namespace Lit
variable (h : Lit k i)
include h

lemma gate_in : gate (base i) ∈ times k i .inner := (h.gate_mem h.root).2

lemma seam_le : seam i ≤ finalInner i := by
  unfold seam finalInner
  rw [← h.stamp_early le_rfl]
  exact h.mono h.gate_in (le_refl i.finish) h.gate_in

lemma seam_stop : seam i ≤ (xAlbum i).hi := by
  rw [seam, ← stamp_entry, xhi_eq]
  exact h.mono (h.times_sub h.entry_mem) (h.times_sub h.stop_mem) h.placed.after.le

lemma inner_upto (ht : t ≤ seam i) :
    t+i.t ∈ i.lineTimes .inner ∧ stamp i .inner (t+i.t) = t := by
  have le := (le_sub_iff_add_le.mp ht)
  exact ⟨le.trans h.gate_in, (h.stamp_early le).trans (add_sub_cancel_right ..)⟩

/-! Stamp ranges: together the cylinders cover all times through final stop. -/

lemma inner_onto (ht : t ≤ finalInner i) :
    ∃ b ∈ i.lineTimes .inner, stamp i .inner b = t := by
  rcases le_total t (seam i) with hs | hs
  · exact ⟨_, h.inner_upto hs⟩
  obtain ⟨b, hb, he⟩ := h.clock_onto h.gate_in (le_refl i.finish) h.gate_in
    ⟨(h.stamp_early le_rfl).trans_le hs, ht⟩
  exact ⟨_, hb.2, he⟩

lemma outer_onto (ht : t ∈ Icc (seam i) (xAlbum i).hi) :
    ∃ b ∈ i.lineTimes .outer, stamp i .outer b = t := by
  unfold seam at ht
  rw [← stamp_entry, xhi_eq] at ht
  exact h.clock_onto (h.times_sub h.entry_mem) (h.times_sub h.stop_mem)
    h.placed.after.le ht

lemma master_rad (ht : t ∈ times k i .outer) :
    rad ((rail i).line (stamp i .outer t)) = 1.5 - rad (evtAt i .outer t) := by
  rw [h.track_master ht, master, rad_cross (h.in_domain ht rfl)]

lemma inner_radius (ht : t ≤ finalInner i) : rad ((rail i).line t) ≤ 1 := by
  obtain ⟨_, hb, rfl⟩ := h.inner_onto ht
  rw [h.track_master (h.times_sub hb)]
  exact h.radius (h.times_sub hb)

lemma outer_small : rad (evtAt i .outer i.stop) ≤ 0.3 := by
  have hr := (h.winds.opt.horizon .outer).range (evtAt i .outer i.stop) trivial
  have gap : rad (evtAt i .outer i.stop) - station.H .outer (evtAt i .outer i.stop) =
      -(design.δ / 2) := h.placed.gap
  price only [hr, gap, h.δpos]

/-- At the outer stop we'd be beyond inner radius one; its stamp isn't realized inside. -/
lemma later : finalInner i < (xAlbum i).hi := by
  by_contra! le
  have m := h.master_rad (h.times_sub h.stop_mem)
  rw [← xhi_eq] at m
  price only [m, h.inner_radius le, h.outer_small]

lemma final_radius : rad ((rail i).line (finalInner i)) = 1 := by
  have hf : i.finish ∈ times k i .inner := le_refl i.finish
  rw [finalInner, h.track_master hf]
  exact h.exits.rim

lemma final_match :
    ∃ b ∈ i.lineTimes .outer, stamp i .outer b = finalInner i ∧
      rad (evtAt i .outer b) = 0.5 := by
  obtain ⟨b, hb, he⟩ := h.outer_onto ⟨h.seam_le, h.later.le⟩
  have hr := h.master_rad (h.times_sub hb)
  rw [he, h.final_radius] at hr
  exact ⟨_, hb, he, by price only [hr]⟩

lemma stamp_gap {u : ℝ} (ht : t ∈ times k i s) (hu : u ∈ times k i s) (le : t ≤ u)
    (gap : 0.2 ≤ |rad (evtAt i s u) - rad (evtAt i s t)|) :
    stamp i s t + k.C⁻¹ ≤ stamp i s u := by
  rw [← le_sub_iff_add_le']
  refine le_trans ?_ (h.increasing ht hu le).1
  have hd := gap.trans (h.radius_lip s u t)
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at hd
  unfold Constants.C
  rw [mul_inv_rev, inv_inv, mul_le_mul_iff_right₀ h.cpos]
  price only [hd, h.Lpos]

lemma finish_gap : finalInner i + k.C⁻¹ ≤ (xAlbum i).hi := by
  obtain ⟨b, hb, he, hr⟩ := h.final_match
  rw [xhi_eq, ← he]
  apply h.stamp_gap (h.times_sub hb) (h.times_sub h.stop_mem) hb.2
  price only [hr, h.outer_small]

/-- Past inner finish the outer track stays strictly below outer radius 0.5. -/
lemma past_final (ht : finalInner i < t) (hu : t ≤ (xAlbum i).hi) :
    1 < rad ((rail i).line t) := by
  obtain ⟨u, hu', rfl⟩ := h.outer_onto ⟨h.seam_le.trans ht.le, hu⟩
  obtain ⟨b, hb, he, hr⟩ := h.final_match
  have bu : b < u := by
    rw [← he] at ht
    by_contra! le
    exact ht.not_ge (h.mono (h.times_sub hu') (h.times_sub hb) le)
  have bw := cyl_window (h.times_sub hb)
  have uw := cyl_window (h.times_sub hu')
  rw [h.master_rad (h.times_sub hu')]
  have hu0 : rad (evtAt i .outer u) < 0.5 := by
    change len (through _ _ _ _ _).1 < _
    rw [← h.exits.flow_change h.good bw uw]
    exact h.below (by rw [Side.sign]; price only [bu]) (h.exits.change h.good bw uw)
      (lt_of_eq_of_lt hr (by price only [bu]))
  price only [hu0]

lemma pre_seam (ht : t < seam i) : rad ((rail i).line t) < 0.5 := by
  obtain ⟨hm, he⟩ := h.inner_upto ht.le
  rw [← he, h.track_master (h.times_sub hm)]
  exact (h.exits.len_lt_iff h.good half hm).mpr (lt_sub_iff_add_lt.mp ht)

lemma cover (ht : t ≤ (xAlbum i).hi) (hs : inCylinder s ((rail i).line t)) :
    ∃ b ∈ i.lineTimes s, stamp i s b = t := by
  cases s with
  | inner =>
    apply h.inner_onto
    by_contra! lt; exact (h.past_final lt ht).not_ge hs
  | outer =>
    apply h.outer_onto ⟨?_, ht⟩
    by_contra! lt; exact (h.pre_seam lt).not_ge hs

/-! ## Work stop and entry buffer -/

lemma entry_gap : (album i).hi + k.C⁻¹ ≤ seam i := by
  have hr : rad (evtAt i .inner (gate (base i))) = 0.5 := h.gate_eq (p := base i) h.root
  have hw (x) (hx : x ≤ (album i).hi+i.t) : rad (evtAt i .inner x) ≤ 0.3 :=
    (h.toBack.rim.work _ (levN 98)).small (h.work98 hx)
  have lt : (album i).hi+i.t < gate (base i) := by
    by_contra! le; price only [hr, hw _ le]
  have e := h.stamp_gap (lt.le.trans h.gate_in) h.gate_in lt.le
    (by price only [hr, hw _ le_rfl])
  rw [h.stamp_early lt.le, h.stamp_early le_rfl, add_sub_cancel_right] at e
  exact e

lemma early_time (ht : t ≤ (album i).hi+i.t) :
    t ∈ i.lineTimes .inner ∧ stamp i .inner t = t-i.t := by
  have hr := h.entry_gap
  unfold seam at hr
  have le : t ≤ gate (base i) := by price only [hr, ht, h.Cpos]
  exact ⟨le.trans h.gate_in, h.stamp_early le⟩

lemma longer : (album i).hi+k.C⁻¹ ≤ (xAlbum i).hi :=
  h.entry_gap.trans h.seam_stop

lemma longer_le : (album i).hi ≤ (xAlbum i).hi := by
  price only [h.longer, h.Cpos]

lemma xhi_le : (xAlbum i).hi ≤ design.B + k.c⁻¹*(2*design.B) := by
  have aa := (h.outer_info h.entry_mem).1
  have bb := (h.outer_info h.stop_mem).1
  have up := (h.increasing (h.times_sub h.entry_mem) (h.times_sub h.stop_mem)
    h.placed.after.le).2
  rw [stamp_entry, ← xhi_eq] at up
  have hb : gate (base i) ≤ i.t+design.B :=
    (show gate (base i) ≤ i.finish from h.gate_in).trans h.escape.2
  have dur : i.stop-i.entry ≤ 2*design.B := by price only [aa, bb]
  price only [up, hb, mul_le_mul_of_nonneg_left dur (inv_nonneg.mpr h.cpos.le)]

/-! ## Lipschitz through entry -/

variable {u : ℝ}

lemma dist_stamp (ht : t ∈ times k i s) (hu : u ∈ times k i s) :
    k.c * dist t u ≤ dist (stamp i s t) (stamp i s u) ∧
    dist (stamp i s t) (stamp i s u) ≤ k.c⁻¹ * dist t u := by
  wlog hle : u ≤ t generalizing u t
  · rw [dist_comm, dist_comm (stamp i s t)]
    exact this hu ht (le_of_not_ge hle)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle),
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h.mono hu ht hle))]
  exact h.increasing hu ht hle

lemma chart_lip (s : Side)
    (ht : ∃ a ∈ i.lineTimes s, stamp i s a = t) (hu : ∃ a ∈ i.lineTimes s, stamp i s a = u) :
    dist ((rail i).line t) ((rail i).line u) ≤ k.C * dist t u := by
  obtain ⟨a, ha, rfl⟩ := ht
  obtain ⟨b, hb, rfl⟩ := hu
  have ha' := h.times_sub ha
  have hb' := h.times_sub hb
  rw [h.track_master ha', h.track_master hb']
  refine (master_lip s (by rintro rfl; exact h.outer_rad ha')
    (by rintro rfl; exact h.outer_rad hb')).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (h.event_lip s a b) (by price))
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.dist_stamp ha' hb').1 h.Cpos.le)
  unfold Constants.C
  rw [mul_assoc _ k.c⁻¹, inv_mul_cancel_left₀ h.cpos.ne', mul_assoc]

lemma track_lip (ht : t ≤ (xAlbum i).hi) (hu : u ≤ (xAlbum i).hi) :
    dist ((rail i).line t) ((rail i).line u) ≤ k.C * dist t u := by
  wlog hle : t ≤ u generalizing t u
  · rw [dist_comm, dist_comm t]
    exact this hu ht (le_of_not_ge hle)
  rcases le_total (seam i) t with he | he
  · exact h.chart_lip _ (h.outer_onto ⟨he, ht⟩) (h.outer_onto ⟨he.trans hle, hu⟩)
  have hs := h.inner_onto (he.trans h.seam_le)
  rcases le_total u (seam i) with hu' | hu'
  · exact h.chart_lip _ hs (h.inner_onto (hu'.trans h.seam_le))
  refine (dist_triangle _ ((rail i).line (seam i)) _).trans ?_
  apply le_trans (add_le_add (h.chart_lip _ hs (h.inner_onto h.seam_le))
    (h.chart_lip _ (h.outer_onto ⟨le_rfl, h.seam_stop⟩) (h.outer_onto ⟨hu', hu⟩)))
  rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  price only [he, hu']

lemma compact (ht : t ≤ (xAlbum i).hi) :
    rad ((rail i).line t) ≤ 1.3 := by
  rcases le_total t (seam i) with hs | hs
  · exact (h.inner_radius (hs.trans h.seam_le)).trans (by price)
  obtain ⟨b, hb, rfl⟩ := h.outer_onto ⟨hs, ht⟩
  rw [h.master_rad (h.times_sub hb)]
  price only [(h.outer_info hb).2]

/-- Resulting schedule, uniform in the lens. -/
lemma schedule : OnSchedule i k.C where
  increasing s t u ht hu hle := by
    have hs : k.c⁻¹ ≤ k.C := by unfold Constants.C; price only [h.cpos, h.Lpos]
    have hs' : k.C⁻¹ ≤ k.c := by price only [hs, h.cpos]
    have step := h.increasing (h.times_sub ht) (h.times_sub hu) hle
    have d := sub_nonneg.mpr hle
    exact ⟨(mul_le_mul_of_nonneg_right hs' d).trans step.1,
      step.2.trans (mul_le_mul_of_nonneg_right hs d)⟩
  early _ := h.early_time
  entry := by rw [stamp_entry]; exact h.entry_gap
  finish := h.finish_gap
  stop := (xhi_eq _).symm
  cover _ hu _ := h.cover hu.2
  trace s t ht _ := by
    have ht' := h.times_sub ht
    refine ⟨?_, ?_, h.read_track ht'⟩
    · cases s with
      | inner => exact (h.mono ht' (le_refl i.finish) ht).trans h.later.le
      | outer => rw [xhi_eq]; exact h.mono ht' (h.times_sub h.stop_mem) ht.2
    · cases s with
      | inner => rw [h.track_master ht']; exact h.radius ht'
      | outer =>
        rw [inCylinder, h.master_rad ht']
        price only [h.radius ht']
  compact _ hu := h.compact hu.2
  lip _ _ ht hu := h.track_lip ht.2 hu.2

/-! ## Pilot travel through a little after stop -/

omit h in
lemma center_rad (t : ℝ) :
    rad ((rail i).nominal.E t (rail i).key) = rad ((rail i).line t) := by
  rw [line_eq, rad, rad, X.tail_add, Case.offset, X.tail_cons, add_zero]

lemma extend (ht : t ≤ (xAlbum i).hi+k.c*k.buffer) :
    (rail i).nominal.Runs t (rail i).key ∧ rad ((rail i).nominal.E t (rail i).key) ≤ 1.4 := by
  rw [center_rad]
  rcases le_total t (seam i) with hs | hs
  · obtain ⟨b, hb, rfl⟩ := h.inner_onto (hs.trans h.seam_le)
    exact ⟨h.runs (h.times_sub hb),
      (h.inner_radius (hs.trans h.seam_le)).trans (by price)⟩
  have hlo := h.times_sub h.entry_mem
  have le := le_add_of_nonneg_right (a := i.stop) h.buffer.le
  have he := h.placed.after.le.trans le
  have hhi : i.stop + k.buffer ∈ times k i .outer := ⟨he, le_rfl⟩
  have hi : t ≤ stamp i .outer (i.stop + k.buffer) := by
    have bd := (h.increasing (h.times_sub h.stop_mem) hhi le).1
    rw [add_sub_cancel_left, ← xhi_eq] at bd
    price only [bd, ht]
  obtain ⟨b, hb, rfl⟩ := h.clock_onto hlo hhi he ⟨(stamp_entry i).trans_le hs, hi⟩
  refine ⟨h.runs (s := .outer) hb, ?_⟩
  have hb' : b ∈ times k i .outer := hb
  rw [h.master_rad hb']
  price only [h.outer_rad hb']

lemma as_cast (ht : t ≤ (album i).hi) :
    t + i.t ≤ i.finish ∧ (rail i).line t = (Cast.rule i).pt (t + i.t) ∧
    (rail i).line t ∈ work 98 := by
  have ht' := add_le_add_left ht i.t
  obtain ⟨hm, he⟩ := h.early_time ht'
  have e := h.track_master (h.times_sub hm)
  rw [he, add_sub_cancel_right] at e
  rw [e]
  exact ⟨hm, rfl, h.work98 ht'⟩

lemma inner_radius' (ht : t ≤ 0) :
    rad ((rail i).nominal.E t (rail i).key) ≤ 0.6 := by
  rw [center_rad]
  have hw := (h.rim.work _ (levN 98)).small (h.as_cast (ht.trans h.hi_pos.le)).2.2
  exact le_trans hw (by price)

lemma deep_tail (ht : t ≤ 0) :
    (rail i).nominal.Deep t (rail i).key ∧
    (rail i).zed t = dil (factor i) ((Cast.rule i).sample (t+i.t)) := by
  have hu : t + i.t ≤ i.t := by price only [ht]
  have hr := h.from_deep_gate h.root (hu.trans h.root.to_gate)
  have hs := And.intro hr.deep hr.zed
  rw [start_base, add_sub_cancel_right] at hs
  exact hs

/-! ## Echo -/

lemma echo (j : ℤ) : (Cast.rule i).Echo j := h.atlas.echo (c := Cast.rule i) h.ok j

lemma echo_t (j : ℤ) : (i.shift j).t = i.t + mark j := (h.echo j).u

lemma echo_y (j : ℤ) : (Cast.rule (i.shift j)).y = (Cast.rule i).y :=
  (h.echo j).y (not_printing i)

lemma echo_stop_stamp (j : ℤ) :
    stamp (i.shift j) .outer (i.shift j).stop = stamp i .outer i.stop := by
  have he := h.atlas.lens_echo h.ok j
  rw [stamp_eq, stamp_eq, Moor.stamp, Moor.stamp, he.stop, he.entry, h.echo_t,
    ← intervalIntegral.integral_comp_sub_right]
  refine congrArg₂ (· + ·) (by ring) ?_
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Moor.speed]
  rw [he.line]
  have hp : Periodic (station.wide .outer) (-mark j) := ((h.periodic _).int_mul j).neg
  rw [sub_eq_add_neg, hp.rhs]
  refine congrArg₂ (· ⬝ᵥ ·) ?_ rfl
  have hm := mix_periodic .outer (-mark j) (event t (i.line .outer t))
  simpa only [Ray.event, ← X.cons_add, add_zero] using hm

lemma echo_catalog (j : ℤ) :
    (survey (i.shift j)).mast = (survey i).mast ∧
    (survey (i.shift j)).key = (survey i).key ∧
    (survey (i.shift j)).hi = (survey i).hi ∧
    (survey (i.shift j)).xHi = (survey i).xHi := by
  rw [survey_eq, survey_eq]
  refine ⟨rfl, ?_, ?_, h.echo_stop_stamp j⟩
  · have es : (Cast.rule (i.shift j)).sample (low (i.shift j)) =
        (Cast.rule i).sample (low i) := by
      rw [show low (i.shift j) = low i + mark j from by
        unfold low; rw [h.echo_t, add_right_comm]; rfl]
      exact (h.echo j).sample _
    exact congrArg (fun z : Phase 3 => dil (-z.2 0)⁻¹ z) es
  · change (Cast.rule (i.shift j)).stop 98 - (i.shift j).t = (Cast.rule i).stop 98 - i.t
    have stop : (Cast.rule (i.shift j)).stop 98 = (Cast.rule i).stop 98 + mark j :=
      (h.echo j).stop (levN 98)
    rw [stop, h.echo_t, add_sub_add_right_eq_sub]

end Lit
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Dock
