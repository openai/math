module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Green
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Packet operations for replaying old data

The short evolution will carry data of the long incoming solution
via a freeze in lab coordinates. We implement the two replay operations
(without/with a factor of freeze-speed) on low packets, including
norm, rate and sync. Also a vacuum calculation with these norms
for incoming field alone.

Paper II, A14/A16. Used in `PreludePlus`, `PreludeStep`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField
open scoped FastPack

/-!
## Slow packets

We need bounds on low packets (all labels satisfying `Label.low`),
costed in the ordinary packet norm, with rates `tFreq`, `zFreq`.
During Pre we can enter and leave these bounds via more general
memory prices (see `of_box`, `box`).
-/

variable [Scale]

namespace Segment
variable {s : Segment}

/-- A packet on a short segment of the cylinder. -/
abbrev Part (s : Segment) := ExteriorPotential.Sheet s.tile

/-- Structural conditions on these low packets. -/
abbrev Plain (p : Part s) :=
  Packet.Horizontal (fun x => s.tFreq x.1) (fun x => s.zFreq x.1 x.2) p

end Segment

open Segment

section
open Memory Packet

variable {s : Segment} {x : TZ} {p q : Part s} {a b : ℝ}

/-- Low packet with segment frequencies and cost bound. -/
structure Coat (s : Segment) (p : Part s) (a : ℝ) : Prop where
  plain : Plain p
  norm : ‖p‖ ≤ a

namespace Coat

theorem val (h : Coat s p a) (i) (x) : ‖p i x‖ ≤ a :=
  (Packet.norm_at_le _ _ _).trans h.norm

theorem mk' (h : Plain p) (hv : ∀ i, ∀ x ∈ s.slab.dom, ‖p i x‖ ≤ a) :
    Coat s p a :=
  ⟨h, Packet.norm_le hv⟩

theorem real (h : Coat s p a) : star p = p := h.plain.real

theorem mono (h : Coat s p a) (hab : a ≤ b) : Coat s p b := ⟨h.plain, h.norm.trans hab⟩

theorem jet (h : Coat s p a) (i) (hx : x ∈ s.slab.dom) :
    JetBound (s.directions x) (p i) x a :=
  (s.jet (h.plain.t i) (h.plain.z i) hx).mono ((p.norm_apply_le i).trans h.norm)

theorem of_jet (hr : star p = p) (hl : ∀ i, ¬Label.low i → p i = 0)
    (hj : ∀ x ∈ s.slab.dom, ∀ i, JetBound (s.directions x) (p i) x a) :
    Coat s p a :=
  mk' (Horizontal.of_jet s.square hr hl (by simpa only [directions_eq] using hj))
    fun i x hx => (hj x hx i).norm

theorem pre_box (hx : x ∈ pre.slab.dom) :
    FocusingFixedPoint.chart.box x =
      Key.box (pre.slab.square (fun x => pre.tFreq x.1) (fun x => pre.zFreq x.1 x.2) x) x := by
  rw [← directions_eq, Chart.box, Chart.dir, directions, (pre_focus _).time, (pre_focus _).axial]
  rw [Chart.τ, Chart.ζ, Chart.Z, FocusingFixedPoint.chart_S hx.1]
  simp [Chart.bar, FocusingFixedPoint.chart]
  rfl

theorem of_box {p : Part pre} (hr : star p = p)
    (h : ∀ x ∈ pre.slab.dom, Pays (FocusingFixedPoint.chart.box x) p a) : Coat pre p a :=
  mk' (Horizontal.of_pays pre.square hr fun _ hx => pre_box hx ▸ h _ hx)
    fun i x hx => (h x hx).norm i

theorem box {p : Part pre} (h : Coat pre p a) (hx : x ∈ pre.slab.dom) :
    Pays (FocusingFixedPoint.chart.box x) p a := by
  rw [pre_box hx]
  exact (h.plain.pays pre.square hx).mono h.norm

theorem nonneg (h : Coat s p a) : 0 ≤ a := (norm_nonneg _).trans h.norm

theorem zero (s : Segment) : Coat s 0 0 := ⟨Horizontal.zero, (norm_zero).le⟩

theorem add (hp : Coat s p a) (hq : Coat s q a) : Coat s (p + q) a :=
  ⟨hp.plain.add hq.plain,
    um_add hp.norm hq.norm⟩

theorem neg (hp : Coat s p a) : Coat s (-p) a :=
  ⟨hp.plain.neg, (norm_neg _).le.trans hp.norm⟩

theorem sub (hp : Coat s p a) (hq : Coat s q a) : Coat s (p - q) a := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Coat s p a) (hq : Coat s q b) : Coat s (p * q) (a * b) :=
  ⟨hp.plain.mul hq.plain s.square, (norm_mul_le ..).trans
    (mul_le_mul hp.norm hq.norm (norm_nonneg _) hp.nonneg)⟩

theorem one (s : Segment) : Coat s 1 1 := by
  exact ⟨Horizontal.one s.square, by simp⟩

theorem smul (hp : Coat s p a) (r : 𝓡) : Coat s (r • p) (‖r‖ * a) :=
  ⟨hp.plain.smul r, (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hp.norm (norm_nonneg _))⟩

theorem smul_U (hp : Coat s p a) : Coat s (U • p) a :=
  (hp.smul U).mono (mul_le_of_le_one_left hp.nonneg (by tfast))

theorem pane (hp : Coat s p a) : Coat s (pane p) a :=
  ⟨hp.plain.pane, (pane_bound _).trans hp.norm⟩

theorem mean (hp : Coat s p a) : Coat s (mean p) a :=
  ⟨hp.plain.mean, (mean_bound _).trans hp.norm⟩

theorem pd (hp : Coat s p a) (v : TZ) (h₁ : ‖v.1‖ ≤ 1) (h₂ : ‖v.2‖ ≤ 1) :
    Coat s (pd v p) a :=
  mk' (hp.plain.pd s.square v) fun i _ hx => by
    rw [pd_apply, TrigonometricField.pd_apply _ _ hx]
    exact (hp.jet i hx).bound [v] (by simpa using of_small hx.1 h₁ h₂)

theorem dt (hp : Coat s p a) : Coat s (dt p) a := hp.pd (1, 0) (by simp) (by simp)

theorem dz (hp : Coat s p a) : Coat s (dz p) a := hp.pd (0, 1) (by simp) (by simp)

theorem red (hp : Coat s p a) : Coat s (red p) a := by
  rw [hp.plain.red_eq]
  exact hp.mean.dz.add hp.pane

theorem gz (hp : Coat s p a) : Coat s (Packet.gz p) a := by
  rw [hp.plain.gz_eq]
  exact hp.mean.add hp.pane.dz

end Coat

end

/-!
## Freezing a packet in laboratory coordinates

Play the old-data motif again in the new evolution.
This operation leaves angular phases alone; reduction commutes
with it. Often followed by a scalar multiplier (`Beat`).

Time freezes at Dawn scale. The boosted coordinate z must be
shifted accordingly. The key rate fact (`loc_dirs`) is that
at the freeze point, even the higher of the two frequencies
is low enough: there is an entire square of available directions.
The positive-order jet goes to that square, despite the shift.
Thus `Coat` on Pre passes to `Coat` even on the full segment.
-/

section
open Set Filter Topology Packet

/- Commuting with `pane` and `red` will come down to the z derivative. -/

private theorem pane_map {s t : Segment}
    (L : TrigonometricField s.slab →L[𝓒] TrigonometricField t.slab)
    (p : Part s) : pane (Pack.map L p) = Pack.map L (pane p) :=
  Pack.ext fun i => by
    simp only [pane_apply, Pack.map_apply, apply_ite L, map_zero]

private theorem red_map {s t : Segment}
    (L : TrigonometricField s.slab →L[𝓒] TrigonometricField t.slab)
    (dz : ∀ f, TrigonometricField.dz (L f) = L (TrigonometricField.dz f)) (p : Part s) :
    red (Pack.map L p) = Pack.map L (red p) :=
  Pack.ext fun i => by
    simp only [red_apply, Pack.map_apply, apply_ite L, map_smul, dz]

/-- Evaluate at frozen time, holding the lab coordinate `z - U t` fixed. -/
@[expose] def location (x : 𝓡 × 𝓡) : 𝓡 × 𝓡 :=
  (freeze x.1, x.2 + U * (freeze x.1 - x.1))

variable {s : Segment} {x : 𝓡 × 𝓡}

theorem at_location (h : x ∈ s.slab.dom) : location x ∈ pre.slab.dom :=
  ⟨mem_pre (s.freeze_mem h.1) (early_freeze _), trivial⟩

theorem Adjacent.location_eq (h : Adjacent x.1) : location x = x := by
  simp [location, h.freeze_eq]

private theorem loc_dirDerivWithin (v) (x : 𝓡 × 𝓡) :
    dirDerivWithin univ v location x =
    (v.1 * freezeSpeed x.1, v.2 + U * (v.1 * freezeSpeed x.1 - v.1)) := by
  have h : HasRegularDerivAlongAt x.1 v.1 freeze (v.1 * freezeSpeed x.1) :=
    ⟨regular_freeze.regAt univ_mem, by
      rw [freezeSpeed, ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]⟩
  have i := HasRegularDerivAlongAt.id (x := x) (v := v)
  have hf := h.comp i.fst
  exact (hf.prod (i.snd.add ((hf.sub i.fst).const_mul U))).eqn

private theorem loc_regular : Regular location :=
  have h := regular_freeze.comp RegularOn.id.fst (mapsTo_univ ..)
  h.prod (RegularOn.id.snd.add ((RegularOn.const U).mul (h.sub RegularOn.id.fst)))

private theorem jet_time (g : 𝓡 → 𝓡) {A} {P : Set (𝓡 × 𝓡)}
    (hg : JetBound {v | ‖v‖ ≤ ‖Dawn‖} g x.1 A)
    (hP : ∀ v ∈ P, ‖v.1‖ ≤ ‖Dawn‖) :
    JetBound P (fun y => g y.1) x A := by
  let P' := {v : 𝓡 × 𝓡 | ‖v.1‖ ≤ ‖Dawn‖}
  have h0 : 0 ∈ P' := norm_zero.trans_le (norm_nonneg _)
  exact hg.comp ((PositiveOrderJetBound.id h0 (fun _ => hP _)).fst_set (fun _ h => h))

/-- Positive-order derivatives respect square radii up to Dawn. -/
private theorem loc_jet (ht : ‖x.1‖ ≤ ‖Dawn‖) {r : ℝ} (hr : r ≤ ‖Dawn‖)
    {P : Set (𝓡 × 𝓡)} (hp : ∀ v ∈ P, ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ r) :
    PositiveOrderJetBound P location x {v | ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ r} := by
  have jf := jet_time _ (jet_freezeSpeed ht) (P := P) (fun w hw => (hp w hw).1.trans hr)
  refine .of_dirDerivWithin (loc_regular.regAt univ_mem) fun v hv vs hvs => ?_
  rw [funext (loc_dirDerivWithin v)]
  obtain ⟨ha, hb⟩ := hp v hv
  have j := (JetBound.const v.1).mul jf
  have k := j.prod ((JetBound.const v.2).add ((JetBound.const U).mul (j.sub (JetBound.const v.1))))
  apply max_le_iff.mp
  refine (k.mono ?_).bound vs hvs
  rw [mul_one, max_self]
  exact max_le ha (max_le hb ((mul_le_of_le_one_left (norm_nonneg _) (by tfast)).trans ha))

/-- Apply at tile cap, to pull back arbitrary packets. -/
private theorem loc_map (s : Segment) : s.slab.Maps pre.slab location :=
  Tile.Maps.of_cjetMap (fun _ => at_location) (loc_regular.mono (subset_univ _)) fun _ hx =>
    loc_jet (norm_le hx.1) (by tfast : ‖K‖⁻¹ ≤ ‖Dawn‖) (fun _ h => h)

/-- Apply at inverse lower frequency bound of the segment, for `Coat`. -/
private theorem loc_dirs (hx : x ∈ s.slab.dom) :
    PositiveOrderJetBound (s.directions x) location x (pre.directions (location x)) := by
  let r := ‖B‖ / ‖Dawn‖
  have rp : 0 < r := by tfast
  refine (loc_jet (norm_le hx.1) (by tfast : r⁻¹ ≤ ‖Dawn‖) (P := s.directions x)
    (fun _ h => ⟨h.1.trans (inv_anti₀ rp (t_lo hx.1)),
      h.2.trans (inv_anti₀ rp (z_lo hx.1))⟩)).mono ?_
  rintro v ⟨ha, hb⟩
  have e : pre.tFreq (location x).1 = r := by
    rw [(pre_focus _).time, show (location x).1 = freeze x.1 from rfl, norm_freeze hx.1]
  rw [← e] at ha hb
  have hu := (at_location hx).1
  exact ⟨ha, hb.trans (inv_anti₀ (z_pos hu) ((pre_focus _).z_le_t hu))⟩

/-- Replay the motif at frozen time. -/
def reprise (s : Segment) : Part pre →L[𝓒] Part s :=
  Pack.map (TrigonometricField.pull (loc_map s))

theorem reprise_at (p : Part pre) (i) (hx : x ∈ s.slab.dom) :
    reprise s p i x = p i (location x) :=
  TrigonometricField.pull_apply (loc_map s) (p i) hx

theorem Coat.reprise (s : Segment) {p : Part pre} {a} (h : Coat pre p a) :
    Coat s (reprise s p) a := by
  refine .of_jet ?_ ?_ ?_
  · change ThroughLayer.reprise s (star p) = _
    rw [h.real]
  · intro i hi
    change TrigonometricField.pull _ (p i) = 0
    rw [h.plain.low i hi, map_zero]
  · intro x hx i
    exact ((h.jet i (at_location hx)).comp (loc_dirs hx)).congr
      (Eventually.mono (s.slab.isOpen.mem_nhds hx) fun _ hy => reprise_at p i hy)

theorem pane_reprise (s : Segment) (p : Part pre) :
    pane (reprise s p) = reprise s (pane p) :=
  pane_map _ p

theorem red_reprise (s : Segment) (p : Part pre) :
    red (reprise s p) = reprise s (red p) :=
  red_map _ (fun _ => TrigonometricField.pd_pull _ _ _ _ fun
    x _ => by rw [loc_dirDerivWithin]; simp [Frame.ez_base]) p

/-- A scalar multiplier evolving at the Dawn rate. -/
structure Beat where
  val : 𝓡 → 𝓡
  reg : Regular val
  jet {t} : ‖t‖ ≤ ‖Dawn‖ → JetBound {v | ‖v‖ ≤ ‖Dawn‖} val t 1

namespace Beat
variable (b : Beat)

private theorem jet_val (hx : x ∈ s.slab.dom) :
    JetBound (s.directions x) (fun y => (b.val y.1 : 𝓒)) x 1 :=
  (jet_time _ (b.jet (norm_le hx.1)) (fun _ h => h.1.trans (t_inv hx.1).le)).ofReal

private theorem ok (s : Segment) : s.tile.Fits (fun x => b.val x) :=
  ⟨(b.reg.mono (subset_univ _)).ofReal,
    1, fun _ hx => (b.jet (norm_le hx)).ofReal.mono_set
      (fun _ h => le_trans (b := ‖K‖⁻¹) h (by tfast))⟩

private def fld (s : Segment) : TrigonometricField s.slab :=
    TrigonometricField.fst (TrigonometricField.of _ (b.ok s))

/-- Multiplicative action on packets. -/
def scale (s : Segment) : Part s →L[𝓒] Part s :=
  Pack.map (ContinuousLinearMap.mul 𝓒 _ (b.fld s))

theorem at_scale (p : Part s) (i) (hx : x ∈ s.slab.dom) :
    b.scale s p i x = (b.val x.1 : 𝓒) * p i x :=
  congrArg (· * p i x)
    ((TrigonometricField.fst_apply _ hx).trans (TrigonometricField.of_apply _ _ hx.1))

theorem coat {p : Part s} {a} (h : Coat s p a) : Coat s (b.scale s p) a := by
  refine .of_jet ?_ ?_ ?_
  · refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
    rw [Pack.star_apply, TrigonometricField.star_apply, b.at_scale _ _ hx, b.at_scale _ _ hx,
      star_mul', ← TrigonometricField.star_apply, ← Pack.star_apply, h.real]
    simp
  · intro i hi
    change b.fld s * p i = 0
    rw [h.plain.low i hi, mul_zero]
  · intro x hx i
    exact (((b.jet_val hx).mul (h.jet i hx)).mono (one_mul _).le).congr
      (Eventually.mono (s.slab.isOpen.mem_nhds hx) fun _ => b.at_scale p i)

theorem pane_scale (p : Part s) : pane (b.scale s p) = b.scale s (pane p) :=
  pane_map _ p

theorem red_scale (p : Part s) : red (b.scale s p) = b.scale s (red p) := by
  refine red_map _ (fun f => ?_) p
  change TrigonometricField.dz (b.fld s * f) = b.fld s * TrigonometricField.dz f
  have hz : TrigonometricField.pd Frame.ez (b.fld s) = 0 := TrigonometricField.pd_fst_eq_zero _ rfl
  rw [TrigonometricField.dz, TrigonometricField.pd_mul, hz, zero_mul, zero_add]

end Beat

private def tempo : Beat := ⟨freezeSpeed, regular_freezeSpeed, jet_freezeSpeed⟩

/-- Reprise with factor of derivative of time change. For example,
velocities and vacuum potentials can be replayed in this convention. -/
def replay (s : Segment) := (tempo.scale s).comp (reprise s)

theorem replay_at (p : Part pre) (i) (hx : x ∈ s.slab.dom) :
    replay s p i x = (freezeSpeed x.1 : 𝓒) * p i (location x) := by
  rw [replay, ContinuousLinearMap.comp_apply, Beat.at_scale _ _ _ hx,
    reprise_at _ _ hx]
  rfl

theorem Coat.replay (s : Segment) {p : Part pre} {a} (h : Coat pre p a) :
    Coat s (replay s p) a :=
  tempo.coat (h.reprise s)

theorem red_replay (s : Segment) (p : Part pre) :
    red (replay s p) = replay s (red p) := by
  simp only [replay, ContinuousLinearMap.comp_apply, Beat.red_scale, red_reprise]

theorem pane_replay (s : Segment) (p : Part pre) :
    pane (replay s p) = replay s (pane p) := by
  simp only [replay, ContinuousLinearMap.comp_apply, Beat.pane_scale, pane_reprise]

private theorem direction (p : Part s) : dt p + U • dz p = pd (1, U) p := by
  rw [dt, dz, ← pd_smul_dir, ← pd_add_dir, Frame.et_base, Frame.ez_base]
  simp

/-- Chain rule at fixed lab coordinate: differentiation of a reprise is a replay. -/
theorem clock_reprise (s : Segment) (p : Part pre) :
    dt (reprise s p) + U • dz (reprise s p) = replay s (dt p + U • dz p) := by
  rw [direction, direction]
  refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
  rw [pd_apply, replay_at _ _ hx, pd_apply]
  have e : dirDerivWithin univ (1, U) location x = freezeSpeed x.1 • (1, U) := by
    rw [loc_dirDerivWithin]
    ext <;> simp
    ring
  change TrigonometricField.pd (1, U) (TrigonometricField.pull _ (p i)) x = _
  rw [TrigonometricField.pd_pull_apply _ _ _ hx, e,
    TrigonometricField.pd_smul_dir, TrigonometricField.smul_apply]
  rw [Algebra.smul_def]

theorem reprise_both (s j : Segment) (p : Part pre) (r) :
    Packet.Sync r (reprise s p) (reprise j p) :=
  fun _ _ hx hx' _ => (reprise_at _ _ hx).trans (reprise_at _ _ hx').symm

theorem replay_both (s j : Segment) (p : Part pre) (r) :
    Packet.Sync r (replay s p) (replay j p) :=
  fun _ _ hx hx' _ => (replay_at _ _ hx).trans (replay_at _ _ hx').symm

theorem reprise_old (s : Segment) (p : Part pre) :
    Packet.Sync {t | Overlap t} p (reprise s p) := by
  intro i x _ hx (h : Overlap x.1)
  rw [reprise_at _ _ hx, h.adjacent.location_eq]

theorem replay_old (s : Segment) (p : Part pre) :
    Packet.Sync {t | Overlap t} p (replay s p) := by
  intro i x _ hx (h : Overlap x.1)
  rw [replay_at _ _ hx, h.adjacent.location_eq, h.adjacent.freezeSpeed_eq, map_one, one_mul]

theorem replay_last (s : Segment) (p : Part pre) (r) :
    Packet.Sync r (replay s p) (0 : Packet HarmonicTransfer.slab) := by
  intro i x hx hx' _
  rw [replay_at _ _ hx, last_freezeSpeed hx'.1, map_zero, zero_mul]
  rfl

end

/-! ## The low packets also work on the wide emitting slab -/

section
open Packet

theorem emitting_sub : HarmonicTransfer.slab.dom ⊆ full.slab.dom :=
  fun _ h => ⟨last_sub_full h.1, h.2⟩

private abbrev small := TrigonometricField.restrict emitting_sub (fun _ h => h)

/-- Restrict a packet to the last slab. -/
def emitting : full.Part →L[𝓒] Skt := Pack.map small

theorem emitting_sync (p) (s) : Packet.Sync s p (emitting p) :=
  fun _ _ _ hx _ => (TrigonometricField.restrict_apply _ _ _ hx).symm

private theorem rate {v ρ} {f : TrigonometricField full.slab} (h : TrigonometricField.Rate v ρ f) :
    TrigonometricField.Rate v ρ (small f) :=
  h.carry small (fun _ => TrigonometricField.pd_restrict ..)
    (fun x hx => ⟨x, emitting_sub hx, rfl, fun _ => TrigonometricField.restrict_apply _ _ _ hx⟩)

theorem Coat.pale {p a} (h : Coat full p a) : Pale .wide (emitting p) a := by
  refine .of_low (Pack.norm_le fun i => ?_) ?_ ?_ ?_ ?_
  · exact (TrigonometricField.norm_restrict_le ..).trans ((p.norm_apply_le i).trans h.norm)
  · change emitting (star p) = _
    rw [h.real]
  · intro i hi
    change small (p i) = _
    rw [h.plain.low i hi, map_zero]
  · exact fun i => rate ((h.plain.t i).mono
      (fun _ hx => (t_pos hx.1).le) (fun _ hx => t_le hx.1))
  · exact fun i => rate ((h.plain.z i).mono
      (fun _ hx => (z_pos hx.1).le) (fun _ hx => z_le hx.1))

end

/-!
## Playing solo

Computations for the vacuum on the focusing slab with only
incoming field present. Used to prepare the pressure defect.
-/

section
open ExteriorPotential Gauge ContinuationToEmission

namespace Coat
variable {s : Segment}

theorem half (s : Segment) : Coat s ExteriorPotential.half 1 := by
  rw [half_real, one_div]
  exact ((one s).smul _).mono (by tfast)

theorem bern {y : Part s} {v : Dir → Part s}
    (hy : Coat s y 1) (hv : ∀ d, Coat s (v d) 1) :
    Coat s (bernTerm y v) 1 := by
  have mul' {p q : Part s} (h : Coat s p 1) (k : Coat s q 1) : Coat s (p * q) 1 :=
    (h.mul k).mono (one_mul _).le
  have vsq d : Coat s ((v d) ^ 2) 1 := by rw [sq]; exact mul' (hv d) (hv d)
  rw [bernTerm, algebraMap_smul]
  exact ((mul' (hv .w) (hy.dt.add hy.dz.smul_U)).sub
    (mul' (half s) (vsq .z))).sub (mul' hy ((vsq .a).add (vsq .w)))

end Coat

namespace Solo

private abbrev k (x : 𝓡 × 𝓡) := pre.zFreq x.1 x.2

private theorem space : SpaceOK pre.tile k where
  rate := pre.rate_z_slab
  slow ht _ _ hz :=
    (z_shift ht (by rw [sub_self, norm_zero]; exact (inv_pos.mpr (t_pos ht)).le) hz.le).le

private theorem slim {t} (ht : t ∈ pre.tile.dom) : Thin pre.tile t k ‖Om‖ where
  dom := ht
  space := space
  bound _ := ((pre_focus _).z_le_t ht).trans (t_le ht)
  small := by tfast

private theorem light {p a} (h : Coat .pre p a) : Light k p := ⟨h.plain.low, h.plain.z⟩

section
variable [Vacuum] [ExRad] [LowQual] [LowSize]

/-- The incoming-field solver preserves our rates and size (on Pre). -/
theorem coated {y p w a b}
    (hy : Coat .pre y b) (vy : Valid y)
    (hp : Coat .pre p a) (hw : Coat .pre w a) :
    IncOutputs fun g => Coat .pre (g y p w) a := by
  have high := inc_horizontal pre.rate_t_slab space vy hy.plain hp.plain hw.plain
  refine IncOutputs.core.imp fun g pick => .mk' (pick high) ?_
  intro i x hx
  have s := pick (thin_inc (slim hx.1) vy (light hy) (light hp) (light hw)
    (fun _ _ => hp.val ..) (fun _ _ => hw.val ..))
  exact s i x.2

end

section
variable {τ : Tile 𝓡}

/-- Negative lab derivative. -/
@[expose] def slope (P : Sheet τ) : Sheet τ :=
  -(Packet.dt P + U • Packet.dz P)

/-- Pressure from incoming pair alone. -/
@[expose] def charge (y H w : Sheet τ) : Sheet τ :=
  slope (H + incInt y (Packet.red H) w .w) +
    bernTerm y (incVel y (Packet.red H) w)

theorem charge_coat [Vacuum] [ExRad] [LowQual] [LowSize]
    {y H w} (hy : Coat .pre y 1) (vy : Valid y)
    (hH : Coat .pre H 1) (hw : Coat .pre w 1) :
    Coat .pre (charge y H w) 1 :=
  have i := coated hy vy hH.red hw
  have j := hH.add (i.incInt .w)
  (j.dt.add j.dz.smul_U).neg.add (hy.bern i.incVel)

variable [FrameCap (τ.prod zTile)]

theorem disc_charge {y H w : 𝓡 → Sheet τ}
    (dy : Disc y) (dH : Disc H) (dw : Disc w)
    (v : ∀ z, ‖z‖ < 1 → Valid (y z)) :
    Disc (fun z => charge (y z) (H z) (w z)) := by
  have i := inc_disc dy (dH.cmap Packet.red) dw v
  have j := dH.add (i.incInt .w)
  have b := bernTerm_disc dy i.incVel
  exact ((j.cmap Packet.dt).add ((Disc.const U).smul (j.cmap Packet.dz))).neg.add b

variable [Vacuum] [Global] [SliceAPI] {w : Wall τ} {a : Base τ} {times : Set 𝓡}
  (v : w.Valid a) {e : Side}
  (hf : Packet.Sync times (w.f a e) (0 : Sheet τ))

include v hf

theorem flat_zero : Packet.Sync times (w.flat a e) (0 : Sheet τ) :=
  (.right (.cvt .refl hf (v e) (v e) e) (.of_eq ((all_zero (v e)).cvt e)))

/-- When self flux vanishes, gauge pressure (taking flat potential
to be `H`) agrees with solo pressure from incoming pair (`H`, `a.W e`). -/
theorem raw_sync {H} (hp : Packet.red H = a.p e) (ht : IsOpen times) :
    Packet.Sync times (w.raw a e H) (charge (w.y a e) H (a.W e)) := by
  have y : Packet.Sync times (w.y a e) (w.y a e) := .refl
  have V d : Packet.Sync times (w.vel a e d)
      (incVel (w.y a e) (a.p e) (a.W e) d) := by
    refine Packet.Sync.right ((y.vel hf (v e) (v e) e d).add .refl) ?_
    exact .of_eq (by
      have h : vel e (w.y a e) 0 d = 0 := (all_zero (v e)).vel e d
      rw [h, zero_add])
  have r : Packet.Sync times (H + w.rise a e)
      (H + incInt (w.y a e) (a.p e) (a.W e) .w) := by
    refine .add .refl (.right ((y.intVel hf (v e) (v e) e .w).add .refl) ?_)
    exact .of_eq (by
      have h : intVel e (w.y a e) 0 .w = 0 := (all_zero (v e)).intVel e .w
      rw [h, zero_add])
  rw [charge, hp]
  exact ((r.dt ht).add (r.dz.smul U)).neg.add (y.bernTerm V ht)

end

end Solo

end

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
