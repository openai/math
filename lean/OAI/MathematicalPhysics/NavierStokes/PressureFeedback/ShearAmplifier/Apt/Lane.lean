module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Voice
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Seat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film

/-!
# Amplification lanes and their geometry

Supply a run for any station, even through early winding.
Then take the station serving each lit label in the last-slot Recipe.
There is a scene (velocity setup). It plays through any allowed
stage collar. At the last two angles match it to the shelf of
the slots, and to a vertical ticket.

All *before writing*: the recording, in fixed geometry.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates
open scoped Matrix Matrix.Norms.Elementwise

namespace Booth

open Cell

/-! ## Visiting any station -/

open Sharp Ellipse in
/-- Geometric observation: the dual vector ellipse of a frame has
height `r`. Under a det-one map the shift of its center and new
height are bounded by condition number times that height. -/
lemma dual_cost [Scale] {R : GramTriple} (h : R.Valid) {F : AsymptoticMatrix3} (det : F.det = 1)
    {M} (fwd : ‖F‖ ≤ M) (inv : ‖F⁻¹‖ ≤ M) :
    let S := R.push F
    max ‖S.shape.r‖ ‖S.shape.η - R.shape.η‖ ≤ M ^ 2 * ‖R.shape.r‖ := by
  intro S
  have ky : R.ky = Fᵀ *ᵥ S.ky := by
    unfold S
    rw [h.push_ky det, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ (by simp [det]), Matrix.transpose_one, Matrix.one_mulVec]
  open scoped Sharp.Rules in
  trop [norm_side (h.push det) R.shape.η, congrArg norm ky, fwd, inv,
    norm_pos_iff.mpr (h.push det).ky_ne, congrArg norm (push_side h det R.shape.η),
    norm_center h]

variable [Scale] [p : Params]

section

open scoped Sharp.Rules Cell.Costs

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]

/-- Same launch, gate, endpoint; possibly less collar. -/
def stint (I : Set 𝓡) : Span := { showtime with I }

structure Part (I : Set 𝓡) : Prop where
  sub : I ⊆ stage
  start : onset ∈ I
  stop : showtime.stop ∈ I
  ord : I.OrdConnected

lemma Part.shorten {I} (h : Part I) {d s} (r : Run showtime d s) :
    Run (stint I) d s where
  span := let t := r.span; ⟨h.ord, h.start, h.ord.out h.start h.stop ⟨t.order, t.order'⟩,
    h.stop, t.order, t.order', t.pre, t.post, fun _ hx _ hy => t.short _ (h.sub hx) _ (h.sub hy)⟩
  pulse := r.pulse
  path := r.path.mono h.sub
  pos _ hx := r.pos _ (h.sub hx)
  bounds _ hx := r.bounds _ (h.sub hx)
  early := by
    rcases r.early with g | ⟨v, k⟩
    · exact .inl fun _ hx => ⟨hx, (g (h.sub hx)).2⟩
    exact .inr ⟨v, k.price, k.mono, fun _ hx => k.low _ ⟨h.sub hx.1, hx.2⟩,
      fun _ hx _ hy => k.moves _ ⟨h.sub hx.1, hx.2⟩ _ ⟨h.sub hy.1, hy.2⟩⟩
  focus := r.focus.mono fun _ hx => ⟨h.sub hx.1, hx.2⟩

variable [HarmonicTransfer.FarApart]

open Ports Slot in
lemma stage_small (t : 𝓡) (ht : t ∈ stage) : -1 ≤ t ∧ t ≤ 3 := by
  have tm : t ∈ hours := ht.1
  have hi : Fringe collarWidth t 2 :=
    Fringe.trans_le (hours_subset_collar tm) (last_lt_upper.le.trans (by norm_num))
  exact ⟨((mem_hours.mp tm).1.lower (by norm_num) (by simpa using leftMargin_lt_one.le)).le,
    (hi.upper (by norm_num) (by norm_num; trop [collarWidth_le])).le⟩

variable [Material.Farm] [LaunchLabels.Address] [InsertionBounds]
variable [WindingPlacement.Interlude] [Screen] [Lights]

lemma timing {f : Focus} (hp : showtime.gate ≤ f.time - 4 * Terminal.window)
    (hq : f.time + 4 * Terminal.window ≤ showtime.stop) :
    showtime.OK f :=
  have pos : 0 < Terminal.window := sp_pos _
  have through : showtime.gate ≤ showtime.stop := by tiny_linarith
  have endpt : showtime.start ≤ showtime.stop := Lights.turn.trans through
  ⟨(Lights.ready (island 0)).ok.ord, Lights.watch ⟨le_rfl, endpt⟩,
    Lights.watch ⟨Lights.turn, through⟩, Lights.watch ⟨endpt, le_rfl⟩, Lights.turn,
    through, hp, hq, fun _ ht _ hr => abs_le.mpr
      (by constructor <;> tiny_linarith [stage_small _ ht, stage_small _ hr])⟩

section
variable [Recipe] [Marker] [Loom.MarkerTiming]

lemma clock_ok (z) : showtime.OK (focus z) :=
  timing (Loom.MarkerTiming.pre _) (Loom.MarkerTiming.post _)

lemma entire : Part stage :=
  let t := clock_ok 0
  ⟨Subset.rfl, t.start, t.stop, t.ord⟩

end

/-!
The early submotion weight controls the displacement of the dual-column
ellipse; D is small so the clock correction to its center
is comparably priced. Thus the width and slope comparisons
for the good norm are affordable in either direction.
-/

variable [Haul.Shipper]

-- Group early transit lemmas by stage.

abbrev screens (j x q) := fun t => (traceAt j x q 14 t).1

namespace Visit

variable {t u : 𝓡}

local notation "w" => Atlas.weight nodeV

def ratio (t u : 𝓡) := w (max t u) / w (min t u)

section

omit [FarApart] [Screen] [Lights]

lemma bright (a) : 0 < w a := zero_lt_one.trans_le (Haul.Shipper.weight _).1

lemma positive (t u) : 0 < ratio t u := div_pos (bright _) (bright _)

lemma fades {a} (ha : a ∈ uIcc t u) : ratio t a ≤ ratio t u :=
  div_le_div₀ (bright _).le (Haul.Shipper.mono (max_le (le_max_left ..) ha.2))
    (bright _) (Haul.Shipper.mono (le_min (min_le_left ..) ha.1))

end

variable {j x q} (v : TraceOK j x q)
include v

local notation "F" => screens j x q
local notation "z" => shapeAt j x q

omit [FarApart] [Material.Farm] [LaunchLabels.Address] [Screen] [Lights] [Haul.Shipper] in
lemma valid (ht : t ∈ stage) : ((mount2 (e j)).push (F t)).Valid :=
  (flag_valid v.unit).push ((v.path 14).det t ht)

omit [FarApart] [Material.Farm] [LaunchLabels.Address] [Screen] [Lights] [Haul.Shipper] in
lemma pos (ht : t ∈ stage) : (z t).1.Pos := (valid v ht).shape_pos

omit [Material.Farm] [LaunchLabels.Address] [Screen] [Lights] [Haul.Shipper] in
lemma priced (ht : t ∈ stage) : Priced (z t).1 ((ShearAmplifier.cap 811.5) ^ 4) :=
  (v.path 14).price v.unit (by trop []) ht (v.cost 14 _ ht)

omit [Haul.Shipper] in
lemma bounds (ht : t ∈ stage) :
    ‖(z t, (z t).Q⁻¹, (z t).D⁻¹)‖ ≤ ShearAmplifier.cap 811.66 := by
  have clk : ‖(z t).T‖ ≤ (ShearAmplifier.cap 811.5) ^ 4 :=
    (v.path 14).clock v.unit ht ((Lights.ready (island j)).long t ht)
      fun _ hu => (priced v ((v.path 14).span ht hu)).Q
  have h := priced v ht
  apply le_trans _ (show (ShearAmplifier.cap 811.5) ^ 4 ≤ ShearAmplifier.cap 811.66 from by trop [])
  exact max_le (max_le (max_le (max_le h.Q h.eta) h.D) clk) (max_le h.Qi h.Di)

omit [Screen] [Lights] in
lemma low (ht : t ∈ showtime.early) : ‖(z t).D‖ ≤ ‖sp (-3.9)‖ := by
  have eq : ‖(z t).D‖ = ‖F t *ᵥ (mount2 (e j)).d‖ :=
    ((mount2 (e j)).push (F t)).norm_D
  rw [eq, mount2, mount_axis]
  exact (v.width 14 t ht.1).trans (by trop [Haul.Shipper.depth t ht.2])

omit [FarApart] [Material.Farm] [LaunchLabels.Address] [Screen] [Lights] [Haul.Shipper] in
/-- Ellipse cost either way across early times. -/
lemma relative (ht : t ∈ showtime.early) (hu : u ∈ showtime.early) :
    max ‖(z u).r‖ ‖(z u).η - (z t).η‖ ≤
      (ShearAmplifier.cap 501 * ratio t u) ^ 2 * ‖(z t).r‖ := by
  let A := F u * (F t)⁻¹
  have dt := (v.path 14).det t ht.1
  have du := (v.path 14).det u hu.1
  have det : A.det = 1 := by simp [A, du, dt]
  have fwd : ‖A‖ ≤ ShearAmplifier.cap 501 * ratio t u := (v.budget 14).early t ht u hu
  have rev : ‖A⁻¹‖ ≤ ShearAmplifier.cap 501 * ratio t u := by
    unfold A
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (by simp [dt]),
      ratio, max_comm, min_comm]
    exact (v.budget 14).early u hu t ht
  have r := dual_cost (valid v ht.1) det fwd rev
  have eq : A * F t = F u := by
    unfold A
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by simp [dt]), mul_one]
  rw [GramTriple.push_push, eq] at r
  exact r

lemma clock_gap (ht : t ∈ showtime.early) (hu : u ∈ showtime.early) :
    ‖(z u).T - (z t).T‖ ≤
      (ShearAmplifier.cap 501 * ratio t u) ^ 2 * ‖(z t).r‖ * ‖sp (-3.9)‖ := by
  let g := fun a => (z a).Q
  have n : NearlyInternalOn g stage := (v.path 14).ni_Q v.unit
  have seg := (v.path 14).ord.uIcc_subset ht.1 hu.1
  have span : ‖u - t‖ ≤ 1 := by
    have long : ∀ t ∈ stage, ‖t - onset‖ ≤ 1 := (Lights.ready (island j)).long
    rw [← sub_sub_sub_cancel_right u t onset]
    trop [long t ht.1, long u hu.1]
  change ‖intervalIntegral onset u g - intervalIntegral onset t g‖ ≤ _
  rw [← intervalIntegral_add_adjacent (n.mono ((v.path 14).span ht.1))
    (n.mono seg), add_sub_cancel_left]
  apply norm_intervalIntegral_le_short (n.mono seg) span
  intro a ha
  have h : a ∈ showtime.early := ⟨seg ha, ha.2.trans (max_le ht.2 hu.2)⟩
  have e : g a = (z a).r * (z a).D :=
    (div_mul_cancel₀ _ (pos v h.1).2.ne').symm
  rw [e]
  trop [relative v ht h, low v h, positive t a, fades ha]

/-- Weight controlling early relative geometry in the scalar solver. -/
lemma hauls {d : Pulse} (hd : d.OK) :
    Hauls showtime.early d.bed z (fun t => (w t) ^ 2) where
  price t := by
    constructor <;> trop [(Haul.Shipper.weight t).1, (Haul.Shipper.weight t).2]
  mono _ _ h := pow_le_pow_left₀ (bright _).le (Haul.Shipper.mono h) _
  low _ ht := low v ht
  moves t ht u hu y := by
    rw [← div_pow]
    rw [← ratio]
    have e : d.bed.slope (z u) y - d.bed.slope (z t) y =
        ((z u).η - (z t).η) + ((z u).T - (z t).T) * d.bed.W y := by
      unfold Bed.slope; ring
    rw [e]
    trop [hd.cost, hd.norm_W y, relative v ht hu, clock_gap v ht hu, positive t u]

lemma run {d : Pulse} (span : showtime.OK d.f) (hd : d.OK)
    (h : Focused d.f z late) : Run showtime d z where
  span := span
  pulse := hd
  path := (v.path 14).ni_state v.unit
  pos _ ht := pos v ht
  bounds _ ht := bounds v ht
  early := .inr ⟨_, hauls v hd⟩
  focus := h

end Visit

end

/-! ## Accumulated spin -/

omit p in
lemma strength_eq {q q' : Address} (h : q.1 = q'.1) (i : Fin 15) :
    q.strength i.castSucc = q'.strength i.castSucc := by
  induction i using Fin.induction with
  | zero => exact q.strength_zero.trans q'.strength_zero.symm
  | succ i ih =>
    rw [← Fin.succ_castSucc, q.strength_succ, q'.strength_succ, ih]
    simp only [Address.dose_cast, h]

lemma strength_price {q : Address} (h : q.Ordinary) (n) :
    ‖q.strength n‖ ≤ spn 1.062 := by
  induction n using Fin.induction with
  | zero => simpa [q.strength_zero] using (Real.exp_pos _).le
  | succ i ih =>
    rw [q.strength_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (h.dose i))

variable [Room] [Stage] [Gates]

section
variable [InsertionBounds] [Tuned]

def Runs (f : Position → 𝓡) : Prop :=
  NearlyInternalOn f floor ∧ ∀ z ∈ floor, ∀ v ∈ steps, Disc (fun t : 𝓡 => f (z + t • v))

lemma slope {g} (ng : Nice g) (u : Position) : Runs (dirDerivWithin univ u g) := by
  refine ⟨(ng.reg.cds_univ region.isOpen [u]).ni, fun z hz v hv => ?_⟩
  obtain ⟨_, hj⟩ := ng.jet
  obtain ⟨_, hr, b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp region.nhds
  obtain ⟨s, w, rfl, _, hw⟩ := NormSurj.normalize 𝓡 hr u
  have hd := (DiscMap.of_cjet region ng.reg hj).fderiv_apply region (b (by simpa using hw))
  apply ((hd.const_smul s hz hv).disc).congr
  intro _ _; rw [dirDerivWithin_univ, map_smul]

variable [Recipe] [Marker] [Keeper]

/-- All pre-final spin strengths meet static tests. -/
lemma rolling (i : Fin 15) : Runs (fun z => (roll 0 z).strength i.castSucc) := by
  induction i using Fin.induction with
  | zero =>
    simp_rw [Fin.castSucc_zero, Address.strength_zero]
    exact ⟨.const _, fun _ _ _ _ => .const _⟩
  | succ i ih =>
    simp_rw [← Fin.succ_castSucc, Address.strength_succ, Address.dose, Fin.lastCases_castSucc]
    have n := slope (Keeper.voices i).toNice (Banner.e (tick i.castSucc))
    exact ⟨ih.1.add n.1.neg, fun _ hz _ hv => (ih.2 _ hz _ hv).add (n.2 _ hz _ hv).neg⟩

end

/-! ## The lit mask -/

variable [Recipe]

open Recipe

/-- Lit position; arbitrary final coordinates. -/
structure Lit (z : Position) : Prop where
  mem : z ∈ floor
  lamp : lit 14 z ≠ 0

/-- Full pulse mask. -/
structure Full (z : Position) : Prop where
  mem : z ∈ floor
  mark : pair z = 1

def dom : Set Position := {z | Full z}

variable {z u : Position}
variable [Marker] [Keeper]

lemma Full.offset (h : Full z) : Recipe.offset z = 1 :=
  Keeper.offset_full z h.mem (h.mark ▸ one_ne_zero)

lemma Full.full (h : Full z) : pulse z = Cell.full (focus z) := by
  rw [pulse, h.mark, h.offset]
  rfl

lemma Full.active (h : Full z) : Active 14 z :=
  Keeper.offset_active z h.mem (h.offset ▸ one_ne_zero)

lemma Full.lit (h : Full z) : Lit z :=
  ⟨h.mem, by rw [Keeper.lights_active 14 z h.mem h.active]; exact one_ne_zero⟩

lemma aura_full (hz : z ∈ floor) (ha : aura z ≠ 0)
    (hu : u ∈ floor) (hl : Lease z u) : Full u :=
  ⟨hu, Keeper.pair_full z hz ha u hl⟩

lemma Same.full (h : Same z u) : Full u ↔ Full z :=
  have e := h.eq Keeper.pairs.1.toBefore
  ⟨fun r => ⟨h.mem, e.symm.trans r.mark⟩, fun r => ⟨h.mem', e.trans r.mark⟩⟩

lemma Same.lamp (h : Same z u) (hl : Lit z) : Lit u :=
  ⟨h.mem', by rw [h.eq (Keeper.lights 14).toBefore]; exact hl.lamp⟩

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]

lemma Full.lane [Location] [Zoned] (h : Full z) : z.1 ∈ FinalInsertion.lanes :=
  active_lane h.mem h.active

/-! ## At the station -/

variable [InsertionBounds]

/-- Island on which to record. -/
def booth (x : AsymptoticVector3) : Port := Classical.epsilon fun j => x ∈ U j

/-- Pre-final shape path at the island. -/
def key (z : Position) := stateOf (booth z.1) z

/-- Preframe with spin and the recipe pulse. -/
def scene (z : Position) : Scene where
  toRig := battery.rig showtime (pulse z) (key z)
  e := e (booth z.1)
  F := pre (booth z.1) z
  spin := (roll 0 z).strength 14

lemma Full.rig (h : Full z) :
    (scene z).toRig = battery.rig showtime (Cell.full (focus z)) (key z) := by
  rw [← h.full]; rfl

lemma Same.scene_eq (h : Same z u) : scene u = scene z := by
  unfold scene key stateOf pre
  rw [h.roll_eq, h.label, h.pulse_eq]

-- Group lane facts under stage hypotheses.
variable [StationLaw]
variable {j : Port}

omit [Room] [Stage] [Gates] [Recipe] [Marker] [Keeper] [Hall] [Encore] [InsertionBounds] in
lemma booth_eq {x} (hx : x ∈ U j) : booth x = j :=
  have ht : x ∈ U (booth x) := Classical.epsilon_spec (show ∃ j, x ∈ U j from ⟨j, hx⟩)
  Station.port_unique ht hx

omit [Room] [Stage] [Gates] [Keeper] in
lemma key_at (h : z.1 ∈ U j) : key z = stateOf j z := by rw [key, booth_eq h]

variable [Location] [Zoned]

omit [InsertionBounds] [StationLaw] in
lemma Lit.booth_mem (hl : Lit z) : z.1 ∈ U (booth z.1) :=
  Classical.epsilon_spec (mask_port hl.mem hl.lamp)

variable [WindingPlacement.Interlude] [Screen] [Cheque]

omit [StationLaw] in
lemma Lit.ordinary (hl : Lit z) : (roll 0 z).Ordinary :=
  Cheque.ordinary Sharp.budget _ _ hl.booth_mem

variable [HarmonicTransfer.FarApart] [Lights] [Haul.Shipper]

lemma Lit.passage (hl : Lit z) : TraceOK (booth z.1) z.1 (roll 0 z) :=
  Sharp.budget.trace hl.booth_mem

section
variable [Loom.MarkerTiming] [Capsular]

/-- Run through a taper, with focus from the capsule. -/
lemma Lit.run (hl : Lit z) : Run showtime (pulse z) (key z) :=
  Visit.run hl.passage (clock_ok z) (pulse_lit hl.mem hl.lamp)
    (Capsular.lit _ z ⟨hl.booth_mem, trivial⟩ hl.lamp).profile

lemma Lit.ready_on {I} (h : Part I) (hu : UniqueDiffOn 𝓡 I) (hl : Lit z) :
    (scene z).Ready I where
  fitted := (h.shorten hl.run).fitted battery
  unit := hl.passage.unit
  unique := hu
  reg := (hl.passage.path 14).reg.mono h.sub
  det _ ht := (hl.passage.path 14).det _ (h.sub ht)
  shape_pre _ _ := rfl
  clock_pre _ _ := rfl
  cost _ ht := (hl.passage.cost 14 _ (h.sub ht)).trans (by trop [])
  strength := (strength_price hl.ordinary _).trans (by trop [])

lemma Lit.ready (hl : Lit z) : (scene z).Ready stage :=
  Lit.ready_on entire (hl.passage.path 14).unique hl

lemma Full.run {I} (h : Part I) (hf : Full z) :
    Run (stint I) (Cell.full (focus z)) (key z) :=
  hf.full ▸ h.shorten hf.lit.run

variable [BatteryTheory] [VelocityTheory]

/-- Ready to answer, including calibration. -/
lemma Full.plays_on {I} (h : Part I) (hu : UniqueDiffOn 𝓡 I) (hf : Full z) :
    (scene z).Plays I :=
  VelocityTheory.law.plays (hf.lit.ready_on h hu)
    (by rw [hf.rig]; exact wired.primed (hf.run h))

lemma Full.plays (hf : Full z) : (scene z).Plays stage :=
  hf.plays_on entire (hf.lit.passage.path 14).unique

/-- Tuning/stability through waves on the lit mask
(absolutely calibrated film only required on full strength). -/
lemma Lit.ticket (hl : Lit z) :
    Vertical.Tuned ⟨showtime.start, showtime.stop⟩ (e (booth z.1)) (Marker.focus (z.1 2))
      (scene z).film.G (scene z).film.B :=
  VelocityTheory.law.tuned hl.ready (wired.resilient hl.run)

end

/-! ## Matching the shelf -/

open Shelf
open DifferentialLayer (beta)

variable [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw]
variable [EdgeProfile] [Shaped] [Profiled] [Shelf] [Commissioned] [Tuned]

variable {t : 𝓡}

/-- Match both frames, normals, shear and spin to the commissioned
shelf. This agreement is what will let us both seed and tune here. -/
lemma Lit.clasp (hl : Lit z) (ht : t ∈ stage) : Clasp (scene z) z t (z.2 17) := by
  let s := scene z
  let j := booth z.1
  let y := z.2 17
  let q := roll strength z
  change Clasp s z t y
  -- Final slot dose, normalized as W.
  have slope : q.2 = s.W y := by
    have nice : Nice shear := by
      rw [← Shaped.voice]
      have u := Profiled.voice.toNice
      exact ⟨u.reg, u.loops, u.jet⟩
    change strength z = _
    rw [strength, Shaped.voice, shear_d nice hl.mem]
    rfl
  -- The last stroke used exactly this site and dose.
  have ky (r : Address) : r.k (e j) (Fin.last 14) = s.tri.ky := by
    exact (Address.k_last ..).trans (final_ky (StationLaw.unit _)).symm
  have before := trace_before j z.1 q (roll 0 z) rfl 14
  have flash : flashAt j z.1 q (Fin.last 14) = s.stroke y := by
    have F : q.film (e j) onset (rootPath z.1) (Fin.last 14).castSucc = s.F :=
      congrArg (Prod.fst ∘ ·) before
    rw [flashAt, Address.stroke, F, ky, Address.g, Fin.lastCases_last, slope]
    rfl
  have trace (n) : Room.world.pathF z (lead (node n)) t = traceAt j z.1 q n t :=
    Commissioned.trace n _ _ hl.booth_mem t ht
  have frame (n) : Room.world.pathM z (lead (node n)).1 t = (traceAt j z.1 q n t).1 :=
    congrArg Prod.fst (trace n)
  have spin (n) (v) : Room.world.pathM z (DifferentialLayer.beta (lead (node n))) t *ᵥ v =
      (q.strength n • s.tri.d) ⨯₃ v := by
    have axial : s.tri.d = d j := mount_axis ..
    rw [World.path_beta, trace, axial]
    exact (Profiled.budget.trace hl.booth_mem).spin n t ht v
  have last : (17 : Fin 18) = node (Fin.last 14).succ := rfl
  exact {
    wx d := tuning_probe d hl.booth_mem ht
    wy d := (tuning 14 d _ _ hl.booth_mem t ht).trans (ky _)
    pre := (frame 14).trans (congrArg (fun v => (v t).1) before)
    axial := (spin 14 _).trans (by simp)
    frame := by
      rw [last, frame, traceAt, Address.film_succ, ← flashAt, flash]
      rfl
    post := by
      have jump : q.strength (Fin.last 14).succ = s.spinAt y := by
        rw [Address.strength_succ, strength_eq (q := q) (q' := roll 0 z) rfl,
          Address.dose, Fin.lastCases_last, slope]
        rfl
      apply Matrix.mulVec_injective
      funext v
      rw [last, spin, jump]
      exact (crossHat_mulVec ..).symm
    stroke := by
      rw [← flash, hours]
      exact Commissioned.rehearsal 14 _ _ hl.booth_mem
    mark := by
      have hz : (t, z) ∈ Room.world.S := ⟨hours.symm ▸ ht, hl.mem⟩
      have x := (Tuned.heading true).fits.printZ Profiled.voice.toNice hz
      funext i
      change m 16 i (Room.world.here (t, z)) = _
      rw [m, Commissioned.finale, World.vertical]
      by_cases e : i = 2
      · rw [e, Pi.single_eq_same, x, Shaped.voice]
        simp only [asymptoticUnitVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rfl
      · rw [Pi.single_eq_of_ne e]
        simp [asymptoticUnitVec, e]
  }

lemma Same.clasp (h : Same z u) (hl : Lit z) (ht : t ∈ stage) :
    Clasp (scene z) u t (u.2 17) := h.scene_eq ▸ (h.lamp hl).clasp ht

open Vertical.Panel

lemma Lit.track_clasp (hl : Lit z) (ht : t ∈ stage) (y : 𝓡) :
    Clasp (scene z) (z.1, track z.2 y) t y := by
  have s : Same z (z.1, track z.2 y) := by
    refine same_last hl.mem rfl fun k hk => ?_
    simp [track, show k ≠ 17 from by rintro rfl; exact lt_irrefl _ hk]
  simpa [track] using s.clasp hl ht

variable [Writer] [Bound]
variable [Loom.MarkerTiming] [Capsular] [BatteryTheory] [VelocityTheory]

lemma exhibit : Exhibit :=
  have last_eq : lastDose = strength := by
    rw [lastDose, Bound.vowel, Commissioned.finale]; rfl
  { budget := by rw [last_eq]; exact Profiled.budget
    align n := by rw [last_eq, Bound.lead]; exact Commissioned.trace n
    tuned j x hx θ lamp := by
      have hl : Lit (x, θ) := ⟨⟨Sharp.space j hx, trivial⟩, lamp⟩
      rw [← booth_eq hx, Bound.lead]
      apply hl.ticket.congr
      · intro t ht y
        exact congrArg (fun F => Fᵀ * F) (hl.track_clasp (Lights.watch ht) y).frame.symm
      · intro t ht y
        exact (hl.track_clasp (Lights.watch ht) y).post.symm.trans (World.path_beta ..) }

end Booth

theorem mount [Cell.BatteryTheory] [Cell.VelocityTheory] :
    WStep (Zoned HarmonicTransfer.FarApart Lights Haul.Shipper Loom.MarkerTiming Capsular
      Shaped Profiled Commissioned StationLaw Keeper Tuned Cheque Bound
      Location Master.Law Issued LongitudeLaw)
      (: Exhibit) := by
  filter_upwards with p
  intros
  exact Booth.exhibit

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
