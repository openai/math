module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutMatch

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty.ThirdRibbonMatchTranscription
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharfAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBlaze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.WaveLimit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Secure
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
-- end internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Replaying packets on the tapes

Final step of Match. `Transcription` supplied rough single-lens
bounds, boundary data and a small Eulerian wave residual for `delta`
(compares the ribbon gust to the packet imprint). Here:

* `Spot.calibrated`: amplify accuracy. Use the shell comparison
  (WaveLimit) to feed the abstract bootstrap (Geography).
* `Tape.settled`: at a visit with tiny splice size, depth agrees with
  splice size up to subpolynomial factors.
* `Cast.compose`: return to Eulerian coordinates in the desired band
  of depths; absent a visit, the imprint vanishes, while during a visit,
  the waves match the imprint.
* `Nominal.reprise`: in the tuned reel we have genuine reprises.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

-- begin internal

open scoped Accelerate

namespace Admiralty
open scoped Dominance Epoch EvRW
attribute [local instance] Beacon.atlas
open Packet ER Gauge
open Filter Function Topology

open Wharf in
theorem beacon : Usually Beacon := by
  unfold Usually
  filter_upwards [atlas, tickets, kiln, blaze] with e a tk hk hb
  exact ⟨a, fun {l} h => (tk l h).1, hk, hb⟩

/-- Additional epoch tools for the amplification and synthesis. -/
class Moor [Epoch] : Prop where
  book : TapeBook tuned
  kit : Reels
  silent : today% wave_silent
  wind : today% breezy
  secure : today% hearth_secure
  rim : Rims
  fir : StationFIR

theorem moor : Usually Moor := by
  unfold Usually
  filter_upwards [tapeBook, reels, wave_silent, breezy, hearth_secure, rims, stationFIR]
    with e b k q w s r f
  exact ⟨b _ (.all tuned_norm), k, @q, w, s, r, f⟩

variable [Epoch] {n : ℕ}

/-! ## Completing the single-lens calibration -/

/-- Axial indicial generator (rotor). -/
abbrev Cast.B (c : Cast n) : ℋ (X n → ℝ → Rotor) :=
  fun q => (c.S q).conductor.axialE

namespace Spot
open scoped Price
open Wedge
variable (x : Spot n)

abbrev T := braise x.eye x.w x.l.t x.u

variable [Beacon]

lemma solo : Solo x.r x.l x.u x.B :=
  (((x.shell.wave.indicial x.shell.ok).field x.shell.ok).clm matOp).mask le_top

variable [Ladder]

abbrev weight : ℋ (X n × X 4 → ℝ) := fun z =>
  Wharf.depth x.l (z.2 0) / Source.crossCoeff ((x.S z.1).pole (z.2 0))

lemma weight_jet : x.jet x.weight x.d := by
  apply x.jet_of_shell
  unfold weight
  simpa only [div_eq_mul_inv, Real.rpow_one, mul_one] using!
    (x.shell.ok.sym_depth 1).mul ((x.shell.wave.inv_cross x.shell.ok).field x.shell.ok)

lemma gain_factor : H.Bd (-Epoch.big 48_000_000) x.T.gain :=
  x.early.gain (b := shellGain rates) (by
    change _ ≤ 0.4 * rates.α 0
    price only [α_low 0])

/-- Consume the Eulerian residual and improve the precision by one H-step
(from `b + a` to `b`). More precisely, this estimates ∂z of the axial
derivative — `amplify` will integrate back twice. -/
lemma gain (b : ℝ) (wind : x.breeze) (hb : -1500 * theta ≤ b)
    (h : Charted x.r x.l x.u x.delta (b + a)) :
    Slice x.r x.l x.u (fun q => pd 1 (traceD (x.B q) (x.delta q))) b := by
  change x.jet (uncurry x.delta) (x.D * K.val ^ (b + a)) at h
  let aim : ℋ ℝ := x.D * K.val ^ b
  -- L: Eulerian wave operator with depth-dependent normalization.
  have wa := (x.weight_jet.smul (x.residual wind)).mono (t := aim) (by
    unfold precision aim
    dominance only [hb])
  -- L' (same in aligned) ≈ L₀ (leading comoving op): the gain here
  -- pays for two derivative losses, even at our inflated costs.
  have err := (x.shell.wave.leading x.shell.ok rfl le_top (into_cap x.r x.l x.u H_speed)
    (fun _ => Dom.refl) (u := fun q => x.diff q ∘ (x.S q).chart) h).mono (t := aim) (by
      change K.g.Dom (_ * speed ^ 2 * x.T.gain) _
      unfold aim
      dominance only [speed_mag, x.gain_factor])
  apply Charted.slice
  refine Sym.congr (wa.sub err) ?_
  evt [x.T.map_lim, x.warm.connects, x.fiber (x.diff_uc wind) 2] with go hc hf
  filter_upwards [go.eventually hc, hf] with z hc hf
  -- L₀ = L - (L' - L₀) via L = L'.
  have algebra {a b c : Ten ℝ} (e : a = b) : c = a - (b - c) := by rw [e, sub_sub_cancel]
  exact algebra (congrArg (x.weight z • ·) (hc (x.diff z.1) hf))

lemma supply (wind : x.breeze) :
    Supply x.r x.l x.σ x.delta x.B 1 (-1500 * theta) x.u :=
  ⟨x.solo, fun e => x.launch wind e _, x.at_port wind, x.rough wind, fun b => x.gain b wind⟩

variable [Moor]

/-- On the matching rectangle (`Boxed`), comoving coordinates,
gust minus imprint meets target precision in symbol class. -/
lemma calibrated (f : x.r.Full) :
    Charted x.r x.l x.u x.delta (-1500 * theta) := by
  -- Axial evolution at center controlled by the hearth spectral bound;
  -- across the rectangle the shell equation supplies the needed accuracy.
  have ha : Steady (x.B x.eye) := by
    intro s t st
    unfold Cast.B
    evrw [(x.lit x.early).anchor]
    obtain ⟨_, w⟩ := Moor.secure.2
    exact ((w s t st).dom_axialE (Moor.secure.1.mono fun h v _ => h v)).of_ordinary
  refine amplify x.tape ha (rough := 1) (fun v hv => ?_) _ x.hu
  exact Spot.supply ⟨x.toCast, v, hv⟩ (Moor.wind _ _ f _ _ x.ok x.play.seed v hv)

end Spot

open Ribbon
variable {r : Reel n} {l : ℋ Kit.Lens}

lemma sound [Moor] (hr : r.Valid) (hs : r.Rest) : Ev (album.SoundAt r.tubes r.p) := by
  suffices hc : r.Center (fun _ => uLoomOn tuned) 1 from (Moor.kit.support hr hc).sound
  refine ⟨fun t => ?_, fun hl => hs _ hl⟩
  have h := Wedge.Shell.sym_freeze (Moor.book.center.pose t)
  refine Wedge.Shell.sym_lift (f := (uLoomOn tuned).pose - baseLoom.pose) (h.cost ?_)
  intro _
  change K.g.Dom RI r.R
  dominance only [hr.cap.mono And.left]

/-!
## Coordinating the splice size with the lens depths

First infer that the visit must be cold from the size being tiny.
Hence the timestamp is exact, and we can use the "ice" placement API.
-/

section Settled

abbrev χ [Cur] := drum 100

variable [Beacon]

variable {x y : ℋ (X 4)}

omit [Epoch] [Beacon] in
@[local ev_congr] lemma cv_iff {E : Type} [TopologicalSpace E] {x y : ℋ E} {a : E}
    (h : Ev (x = y)) : Cv x a ↔ Cv y a :=
  tendsto_congr' h

lemma Tape.placed_chart (h : Tape r l) (visit : r.On l y x) (hs : r.Rest) :
    FitsCase (rail l) (y 3) x (chartInv x) ∧
    (Frost (rail l) (y 3) →
      Ices (rail l)
        ((r.reed l).fwd (rail l) (r.tube l) r.p y + (album l).offset)
        (chartInv x)) := by
  have hb : Ev ((r.L l r.p).back = chartInv) := by
    evt [hs l h.ok] with hr
    unfold Loom.back
    rw [hr]
    rfl
  evrw [← hb, ← visit.place]
  have here := h.product.placed (x := y) (on_reed visit)
  exact ⟨here.2.1, here.2.2.1⟩

lemma Tape.settled (h : Tape r l) (visit : r.On l y x) (rest : r.Rest) :
    let d : ℋ ℝ := Splice.size (chartInv x)
    (¬ K.Lo 0 d) → K.g.Dom d (Wharf.depth l (x 0)) ∧ K.g.Dom (Wharf.depth l (x 0)) d := by
  intro d hd
  let z : ℋ (X 4) := chartInv x
  have rn : Ev (0 ≤ χ.ρ z) := .all (Atlas.good.weights.rho_nonneg _)
  change ¬ K.Lo 0 (max (χ.ρ z) |χ.v z|) at hd
  have ht : ¬ K.Lo 0 (χ.rel z) := by
    have hθ : ¬ K.g.Dom (1 : ℋ ℝ) ‖χ.θ z‖ :=
      mt Atlas.good.weights.one_dom_rho.mpr (show ¬ K.g.Dom (1 : ℋ ℝ) (χ.ρ z) by
        dominance only [rn, hd])
    have norm : Ev (‖χ.rel z‖ = max |χ.v z| ‖χ.θ z‖) := .all (χ.norm_rel _)
    dominance only [norm, hd, hθ]
  have pc := h.placed_chart visit rest
  have cold : Frost (rail l) (y 3) := by
    by_contra e
    exact ht (pc.1.warm e)
  let u : ℋ (X 4) := (r.reed l).fwd (rail l) (r.tube l) r.p y + (album l).offset
  have eq : Ev (u 0 = x 0) := by
    evt [h.mapping (on_reed visit) cold, h.timestamp visit cold] with m p
    exact (congrArg (fun z => z 0) m.1).trans p
  have cuff : ordinary.Dom (χ.v z) (χ.ρ z) :=
    pc.1.cuff (by change Cv (χ.rel z) 0; rw [cv_zero_iff]; dominance only [ht])
  have ice := pc.2 cold
  have sh : ordinary.Dom (Wharf.depth l (u 0)) (χ.ρ z) := ice.shell
  have sh' : ordinary.Dom (χ.ρ z) (Wharf.depth l (u 0)) := ice.shell'
  evrw [← eq]
  change K.g.Dom (max (χ.ρ z) |χ.v z|) _ ∧ K.g.Dom _ (max (χ.ρ z) |χ.v z|)
  constructor <;> dominance only [rn, cuff, sh, sh']

end Settled

/-!
## From calibration back to Eulerian waves

Use `Postage` for the target match precision and `toll` for the
post-transfer Eulerian derivative/plot costs.
-/

abbrev surcharge : ℋ ℝ := H.val ^ Epoch.big 47_000_000
abbrev toll (r : Reel n) [Cur] (l : Kit.Lens) (t : ℝ) : Fin n ⊕ Fin 4 → ℝ :=
  let b := surcharge / Wharf.depth l t
  Sum.elim (b • r.pc l t) (fun _ => b)

def Postage (r : Reel n) (l : ℋ Kit.Lens) (f : ℋ (X n → TenF)) (x : ℋ (X 4)) :=
  K.g.Sym ⊤ (uncurry f) (r.p, x) (toll r l (x 0))
    (Wharf.depth l (x 0) ^ Source.m rates * K.val ^ (-1500 * theta)) Mask.simple.left

namespace Spot

variable (x : Spot n)

abbrev tolls : ℋ (Fin n ⊕ Fin 4 → ℝ) := toll x.r x.l x.t

variable [Ladder]

-- Enough room for the inverse chart in the Eulerian costs.

lemma room (i) : K.g.Dom (x.d⁻¹ * x.C i) (speed⁻¹ * x.tolls i) := by
  cases i with
  | inl i =>
    change K.g.Dom (_ * (speed * x.w i)) (_ * (surcharge / x.d * x.w i))
    unfold surcharge
    dominance only [speed_mag]
  | inr i =>
    change K.g.Dom (_ * speed) (_ * (surcharge / x.d))
    unfold surcharge
    dominance only [speed_mag]

lemma to_toll (i) : K.g.Dom (x.C i) (x.tolls i) := by
  dominance only [x.room i, speed_mag, x.dpos, x.d_bd]

variable [Beacon]

lemma back_fits : K.g.Fits ⊤ (uncurry x.back) (x.eye, x.v) x.tolls (fun _ => speed) := by
  refine Drift.fits (s := speed⁻¹) (x.shell.driftInv.reprice
    (fun i => (x.low_le i).trans (x.to_toll i)) ?_) (fun _ => by dominance only)
  intro i
  change K.g.Dom (x.d⁻¹ * x.R⁻¹ * x.low i) _
  dominance only [x.room i, x.RI_le, x.low_le i]

lemma arrival (edge : Edge x.l x.t) :
    ∃ y : ℋ (X 4), x.r.On x.l y x.v ∧ Ev ((album x.l).Clear y) := by
  obtain ⟨y, visit, time, _⟩ := x.tape.cover (x.play.seed.mono fun h => h _) x.hu
  refine ⟨y, ⟨x.ok, visit.box, ?_⟩, ?_⟩
  · evt [visit.place, x.lab_eq] with eq lab
    unfold v
    rw [← lab]
    exact eq
  · have small : Ev (breadth ≤ 2) := by dominance only [breadth_mag]
    evt [time, edge.left, x.early.cold_hi x.ok, small] with time lo hi small
    refine ⟨time.1, ?_⟩
    rw [show y 3 = x.t - x.l.t from eq_sub_of_add_eq time.2.1]
    refine ⟨?_, hi⟩
    change _ + breadth ≤ _
    unfold Wharf.start at lo
    linarith only [small, lo]

variable [Moor]

-- Reprise pulls the gust into the comoving frame, giving the
-- calibrated difference estimate; now compose with the inverse.

lemma returned (full : x.r.Full) : Postage x.r x.l x.diff x.v := by
  refine Sym.congr (Sym.fiber (f := uncurry x.delta) ?_ (x.back_fits.mask le_top)) ?_
  · have eq : Ev (uncurry x.back (x.eye, x.v) = x.u) :=
      (x.round_point x.early).mono fun h => h.1
    evrw [eq]
    exact Sym.cost (x.calibrated full) (fun | .inl i => x.to_toll (.inl i) | .inr _ => .refl)
  · evt [x.round (x := x.v) x.early] with hr
    filter_upwards [hr] with z hz
    exact (congrArg (x.diff z.1) hz.2).symm

-- At splice depths, points of the calibration box lift to a
-- *clear* visit on the ribbon, so we are estimating the waves
-- themselves, not just that lens's gust.

lemma arrived (full : x.r.Full) (rest : x.r.Rest) (edge : Edge x.l x.t) :
    x.r.Composed x.l x.S x.m x.v := by
  obtain ⟨y, visit, clear⟩ := x.arrival edge
  refine ⟨fun no => (no ⟨y, visit⟩).elim, fun _ _ => ?_⟩
  refine Sym.congr (x.returned full) ?_
  evt [visit.place, visit.ok, clear, sound x.valid rest] with he ok clear good
  have eq := good.clear ok clear
    (fun q i => (x.r.tube i q).wave (album i).s (x.r.Q i q) 0)
  rw [he] at eq
  filter_upwards [eq] with z hz
  exact congrArg (· - x.imprint z.1 z.2) hz

end Spot

namespace Cast

variable [Ladder] [Beacon] [Moor] (c : Cast n)
variable {x y : ℋ (X 4)}

-- A visited point without a box lift will instead have tiny
-- concentration weight rc. Hence the *whole* wave is negligible
-- to any power precision (Wharf API). Use that flexibility to pay
-- for reducing derivative costs: only fixed finite orders at once;
-- depth bounded below at splice.

lemma inaudible (full : c.r.Full) (rest : c.r.Rest) (edge : Edge c.l (x 0))
    (visit : c.r.On c.l y x) (tiny : ¬ K.Lo 0 ((album c.l).s.rc y)) :
    Postage c.r c.l c.r.waves x := by
  let d : ℋ ℝ := Wharf.depth c.l (x 0)
  have icy := c.tape.icy visit edge.early
  have eq : Ev ((album c.l).s.d (y 3) = d) := by
    evt [c.tape.timestamp visit icy] with e
    unfold d Wharf.depth Wedge.depth
    rw [← e, add_sub_cancel_right]
    rfl
  have dp : Ev (0 < d) := depth_pos
  have lo : K.Lo (-0.50 * p) d := edge.lower
  have quiet := Moor.silent full (sound c.valid rest) visit tiny
  evrw [eq] at quiet
  refine (Sym.absorb (fun b => (quiet b).mono ?_) (s := 1) ?_
    (-0.50 * p * Source.m rates + -1500 * theta)).mono ?_
  · dominance only
  · intro i
    refine ⟨2 * p, ?_⟩
    cases i with
    | inl i =>
      change K.g.Dom (H.val ^ (3.5 : ℝ) / d ^ 4 * c.pc (x 0) i)
        (_ * (surcharge / d * c.pc (x 0) i))
      unfold surcharge
      dominance only [lo, dp]
    | inr i =>
      change K.g.Dom (H.val ^ (3.5 : ℝ) / d) (_ * (surcharge / d))
      unfold surcharge
      dominance only
  · change K.g.Dom _ (d ^ _ * _)
    dominance only [lo, dp, Atlas.good.m_positive]

/-- Finish on the splice depth band. If lifted to the chart rectangle, use
`arrived`. Otherwise the imprint vanishes; during any visit, by coverage,
the visit is tiny in ribbon concentration weight, so use `inaudible`. -/
lemma compose (full : c.r.Full) (rest : c.r.Rest) (edge : Edge c.l (x 0)) :
    c.r.Composed c.l c.S c.m x := by
  by_cases ex : ∃ u : ℋ (X 4), Boxed c.l c.σ u ∧ Ev (c.lab c.eye u = x)
  · obtain ⟨u, box, h⟩ := ex
    let s : Spot n := ⟨c, u, box⟩
    change Ev (s.v = x) at h
    evrw [← h] at edge
    evrw [← h]
    exact s.arrived full rest edge
  · have quiet : Ev (uncurry c.imprint =ᶠ[𝓝 (c.eye, x)] 0) :=
      (c.channel edge.early).resolve_right fun ⟨box, _⟩ =>
        ex ⟨_, box, (c.round_point edge.early).mono And.right⟩
    refine ⟨fun _ => quiet, fun y visit => ?_⟩
    have tiny : ¬ K.Lo 0 ((album c.l).s.rc y) := by
      intro h
      obtain ⟨u, hu, eq⟩ := c.tape.inside visit edge.early h (c.play.seed.mono fun h => h _)
      refine ex ⟨u, hu, ?_⟩
      evt [eq, c.lab_eq] with e f
      rw [← f]
      exact e
    refine Sym.congr (c.inaudible full rest edge visit tiny) ?_
    evt [quiet]
    filter_upwards [quiet] with z hz
    exact sub_eq_self.mpr hz

end Cast

/-!
## Putting the tuned reel into Reprise

For the gap condition we need a boxed host-tail estimate (`dock`):
move a split tail bound from the canonical box into comoving coordinates.
Since this reel has no plot variables, it suffices to prove a pure spacetime
bound.
-/
namespace Nominal

abbrev film := uReel tuned
abbrev shelf := roll RI

variable [Moor]

lemma full : film.Full := Moor.book.full

lemma unwrap : Ev (∀ z, chartInv (chart z) = z) := by
  obtain ⟨_, _, v, h⟩ := Moor.book.part.frame_compact
  exact h.mono fun h _ => Source.unchart_chart (v _ (h _))

variable [Ladder] [Beacon]

abbrev sweep (l : ℋ Kit.Lens) : ℋ (X 4 → X 4) :=
  Wedge.com Cyl.focus rates l.t

-- The tuned lens's calibration box maps to the active punctured
-- region by the coverage/placement API.

lemma berth (ok : Ev l.Ok) {u : ℋ (X 4)} (box : Boxed l (ticket l).seed u) :
    Ev (sweep l u ∈ shelf.slow.active ∩ shelf.slow.punct) ∧ Ices (rail l) u (sweep l u) := by
  have t : Tape film l := ⟨full.toValid, ok⟩
  have rest : film.Rest := fun _ _ => .all rfl
  obtain ⟨y, visit, img, _⟩ := t.cover (Ev.all rfl) box
  change film.On l y (chart (sweep l u)) at visit
  have cold := t.icy visit box.early
  have pc := t.placed_chart visit rest
  have eq : Ev ((film.reed l).fwd (rail l) (film.tube l) film.p y + (album l).offset = u) :=
    img.mono fun h => h.2.2.2
  have place := pc.1.aligned
  have ice := pc.2 cold
  have here : Ev (chartInv (chart (sweep l u)) = sweep l u) :=
    unwrap.mono fun h => h _
  evrw [here] at place
  evrw [eq, here] at ice
  refine ⟨?_, ice⟩
  evt [place, ice.active] with pl act
  exact ⟨act, (interior_subset pl).2⟩

abbrev remainder : ℋ TenF := (uDraftOn tuned).host - uPartOn tuned

lemma dock (ok : Ev l.Ok) {u : ℋ (X 4)} (box : Boxed l (ticket l).seed u) :
    K.g.Sym ⊤ (remainder ∘ sweep l) u (fun _ => H.val ^ 4)
      (Wharf.dt l u ^ (0.4 : ℝ)) := by
  let d : ℋ ℝ := Wharf.depth l (u 0)
  let y : ℋ (X 4) := sweep l u
  let ρ : ℋ ℝ := shelf.slow.ρ y
  have dp : Ev (0 < d) := depth_pos
  have slow : Wedge.GoodSlow K.g shelf.slow :=
    (Moor.kit.roll_ok full.cap).good Moor.rim
  obtain ⟨act, ice⟩ := berth ok box
  have rd : ordinary.Dom ρ d := ice.shell'
  have rp : Ev (0 < ρ) := slow.rho_pos act
  have dt : K.Bd (-0.30 * p) d := box.early.bound
  have tail := ((Moor.book.inner full.cap).host y).tail act
  have j := slow.box_change (c := l.t) (f := remainder) (y := u)
    act tail (.all rfl) ice.shell.of_ordinary
  refine (j.mono ?_).cost ?_
  · change K.g.Dom (1 * ρ ^ Source.m rates) ((d ^ Source.m rates) ^ (0.4 : ℝ))
    dominance only [dp, rp, dt, rd, Atlas.good.m_positive]
  · intro i
    refine (slow.cap_stripe act i).trans ?_
    have eq : Ev (shelf.slow.wid (sweep l u) = (album l).s.ℓ) := ice.stripe
    have lo : H.Lo (-0.98) (album l).s.ℓ := Tariff.waist_lo (Tariff.lens l.track)
    dominance only [eq, lo]

lemma reprise (ok : Ev l.Ok) :
    film.Reprise l (fun _ => hearth) (fun _ => (ticket l).letter) where
  zero := .all rfl
  funded := ⟨0, 0, .all (by intro; simp), fun i => i.elim0⟩
  pose := .all (fun _ => rfl)
  frozen := by
    evt [Moor.fir.f, Moor.fir.lam] with hf hl
    intro _
    let b := (station.law .inner).base
    change (⟨b.a, 0, 0⟩ : Frozen) = b
    rw [← hf, ← hl]
  seed := .all (fun _ => rfl)
  inc := .all (fun _ => (ticket l).replay.symm)
  lit t _ := Beacon.kiln.hearth_lit _ _ _ _ full.cap
  gap u box := by
    refine Sym.congr (Wedge.Shell.sym_lift (dock ok box)) ?_
    evt [unwrap] with h
    filter_upwards with z
    change remainder (chartInv (chart (sweep l z.2))) = _
    rw [h]
    rfl

end Nominal

end Admiralty
open Admiralty

-- end internal

/-- Replay theorem for a packet at clip depths. See `Recomposer` in Match. -/
public theorem recomposer : Usually Recomposer := /-impl-/ by
  unfold Usually
  filter_upwards [ladder, beacon, moor] with e ld hb m
  refine ⟨?_, ?_, ?_, fun _ => Nominal.reprise⟩
  · intro n r l S msg v ok rp
    exact Cast.ink ⟨r, l, S, msg, v, ok, rp⟩
  · intro n r l S msg f rest ok rp x edge
    exact Cast.compose ⟨r, l, S, msg, f.toValid, ok, rp⟩ f rest edge
  · intro n r l y x v rest visit
    exact Tape.settled ⟨v, visit.ok⟩ visit rest

/-! ## Additional geography of the matching box -/

namespace Wharf
open Ribbon
variable [Epoch] {l : ℋ Kit.Lens}

/-- Power bound on depth in the matching time range. -/
public theorem time_depth {t : ℋ ℝ} (ht : Ev (time l t)) :
    K.Bd (-0.30 * p) (depth l t) := /-impl-/
  Early.bound ht

/-- Points in the matching box are concentrated about the rail key. -/
public theorem box_key {σ : ℋ Seed} {R : ℋ ℝ} {u : ℋ (X 4)}
    (h : SeedOK (rail l) R σ) (hu : Ev (box l σ u)) :
    Fleck (X.tail u) (rail l).key.1 := /-impl-/
  (Boxed.labelled hu).trans (label_near h)

end Wharf

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
