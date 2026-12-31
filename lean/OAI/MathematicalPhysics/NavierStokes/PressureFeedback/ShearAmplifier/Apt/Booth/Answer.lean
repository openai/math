module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Booth.Strip
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger

/-!
# Answering on the lanes

Apply cell Lag response to a mode strip and get a strip. Uniform
in the positive integer mode. Used in two ways:

* in variable worlds on the echo sources;
* in the full plan with gates, on single modes of the through-space.

This completes the Reel replay. First a preliminary on the echo worlds:
how a testing plan sees niceness there.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt.Booth

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp Cell MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates
open scoped Matrix Matrix.Norms.Elementwise
open SeedResponse (Lag VecC Source Fix)

variable [Scale]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-!
## Setup for rewind

An alternative world covering the lanes, with testing widths
fitting inside K-world (such extensions support more echoes).
Use the same mounted family, through less of the time collar.
The plan on this world uses all strict directions, and no hues.
Thus it still tests niceness.
-/

namespace Recut

open Real (exp)

abbrev Work := World (Fin 19)

variable (w : Work)

abbrev radius := exp (-w.bt)

def step (v : Position) : Test := ⟨v, w.U, fun _ _ _ => False⟩

/-- Plan on such a world; all strict directions and no hues. -/
def cut : Plan where
  I := w.U
  labels := w.W
  tests := (step w) '' {v | ‖w.cap v‖ < 1}
  arc _ := {d | ‖d‖ < radius w}

variable {w}
variable {t d : 𝓡} {v z : Position}

lemma linear : IsLinearMap 𝓡 w.cap where
  map_add := by simp [World.cap, mul_add]
  map_smul := by simp [World.cap]

lemma tempo (hd : ‖d‖ ≤ radius w) : (d, 0) ∈ w.dirs :=
  ⟨hd, show ‖w.cap 0‖ ≤ 1 by rw [linear.map_zero]; simp⟩

lemma motion (hv : ‖w.cap v‖ ≤ 1) : (0, v) ∈ w.dirs :=
  ⟨show ‖(0 : 𝓡)‖ ≤ radius w by rw [norm_zero]; exact (Real.exp_pos _).le, hv⟩

variable (hw : w.OK)
include hw

lemma time (ht : t ∈ w.U) (hd : ‖d‖ < radius w) (u) (hu : u ∈ MovingDomain.slit) :
    t + u * d ∈ w.U :=
  hw.u_add ht (by trop [hd, MovingDomain.norm_le_of_slit hu])

lemma move (hz : z ∈ (cut w).lot) (hv : ‖w.cap v‖ < 1) {u : 𝓡} (hu : ‖u‖ < 1) :
    z + u • v ∈ (cut w).lot :=
  (hw.region.add_smul (x := (w.start, z)) ⟨hw.start, hz⟩ (motion hv.le) hu).2

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {f : Pt → E} {C : ℝ}

/-- Niceness implies cut rates (converse below). -/
lemma charge (h : w.Nice f) : ∃ C, (cut w).Bill f C := by
  obtain ⟨C, hj⟩ := h.jet
  obtain ⟨x, hx⟩ := hw.ne
  refine ⟨C, (hj (w.start, x, 0) ⟨hw.start, hx, trivial⟩).nonneg, h.reg.ni,
    (fun _ hq => (hj _ hq).norm), ?_, ?_, ?_⟩
  · intro z t d hz ht hd
    obtain ⟨c, hc, r⟩ := MovingDomain.exists_dilator hd
    have dir : c • (d, 0) ∈ w.dirs :=
      by simpa using tempo (show ‖c * d‖ ≤ radius w by rw [norm_mul]; exact r.le)
    have stays (u : 𝓡) (hu : u ∈ MovingDomain.slit) : (t, z) + u • (d, 0) ∈ w.S :=
      ⟨time hw ht hd u hu, by simpa [cut] using hz.1⟩
    simpa using MovingDomain.fare_of_cjet h.reg hw.open_S stays (fun u hu => hj _ (stays u hu)) hc dir
  · rintro _ z t ⟨v, hv, rfl⟩ hz ht
    simpa [step] using (DiscMap.of_cjet hw.region h.reg hj (show (t, z) ∈ w.S from ⟨ht, hz⟩)
      (motion (le_of_lt hv))).disc
  · rintro _ _ _ _ _ ⟨_, _, rfl⟩ _ h; exact h.elim

lemma narrow_line (b : (cut w).Bill f C) (h : (t, z) ∈ w.S)
    (hd : ‖d‖ < radius w) (hv : ‖w.cap v‖ < 1) : Disc (fun u : 𝓡 => f ((t, z) + u • (d, v))) := by
  let := ModelVectorSpace.complete (Y := E)
  let := ModelVectorSpace.ultraDist (Y := E)
  refine (BDisc.diag (A := C) (g := fun x y => f (t + x * d, z + y • v)) ?_ ?_).disc
  · exact fun y hy => (b.fare (move hw h.2 hv hy) h.1 hd).bdisc
  · intro x hx
    have ht := time hw h.1 hd x (MovingDomain.slit_of_norm_lt hx)
    exact (b.disc (l := step w v) ⟨_, hv, rfl⟩ h.2 ht).bdisc fun _ hu =>
      b.bound _ ⟨ht, move hw h.2 hv hu⟩

/-- Recover all discs from strict directions using a dilator. -/
lemma nice (b : (cut w).Bill f C) (lp : w.Loops f) : w.Nice f := by
  have dm : DiscMap 𝓡 w.S w.dirs f C := by
    rintro ⟨t, z⟩ h ⟨d, v⟩ ⟨hd, hv⟩
    apply Disc.bdisc _ (fun _ hu => b.bound _ (hw.region.add_smul h ⟨hd, hv⟩ hu))
    intro r hr
    obtain ⟨c, hc, hcr⟩ := MovingDomain.exists_dilator hr
    have a : ‖(c * r) • d‖ < radius w := by trop [hd, hcr]
    have g : ‖w.cap ((c * r) • v)‖ < 1 := by
      rw [linear.map_smul]
      trop [hv, hcr]
    have ne := norm_pos_iff.mp (zero_lt_one.trans hc)
    simpa only [← Prod.smul_mk, smul_smul, mul_right_comm c⁻¹ _ (c * r), inv_mul_cancel_left₀ ne]
      using narrow_line hw b h a g c⁻¹ (by trop [hc])
  exact ⟨dm.regOn hw.region b.ni, lp, C, fun _ h => dm.cjet hw.region b.ni h⟩

end Recut

/-!
## Answering strips
-/

variable [Params] [Room] [Stage] [Gates] [Recipe] [Marker]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [InsertionBounds]

/-- Availability of family and lane solutions. -/
structure PlaysHere (w : Plan) : Prop where
  valid : w.core.Valid
  pay : w.core.Pays scene
  plays {z} : Full z → (scene z).Plays w.I

/-- Lag response, seed and tuning coefficient. -/
abbrev Output := (VecC × 𝓒) × 𝓒 × 𝓒

/-- Lane solutions, zero extended. Make explicit: the second component
(seed) is time-independent and third (tuning coefficient) constant in t,Y. -/
def answer (n : ℕ) (g : Position → Lag) (z : Position) : Cloth Output :=
  let take := dom.indicator (fun u => (scene u).take n (g u)) z
  fun t y => ((take t y).1, (take 0 y).2.1, (take 0 0).2.2)

lemma answer_eq (n g) : answer n g = dom.indicator (fun z => (scene z).take n (g z)) := by
  funext z
  unfold answer
  by_cases hz : z ∈ dom
  · rw [indicator_of_mem hz]; rfl
  · rw [indicator_of_notMem hz]; rfl

lemma answer_full {n g z} (hz : Full z) : answer n g z = (scene z).take n (g z) := by
  rw [answer_eq, indicator_of_mem (show z ∈ dom from hz)]

namespace PlaysHere

variable {w : Plan} {n : ℕ} {g f : Position → Lag} {gate : Bool}
variable {C D : ℝ} {z : Position}
variable (h : PlaysHere w) (hn : 1 ≤ n)
variable (hg : Strip w gate filmSeat.live g C)
include h hn hg

lemma linear (hf : Strip w gate filmSeat.live f D)
    (hz : Full z) {k : Lag} {a b : 𝓒} (e : EqOn k (a • g z + b • f z) w.I) :
    EqOn ((scene z).take n k)
      (a • (scene z).take n (g z) + b • (scene z).take n (f z)) w.I :=
  (h.plays hz).linear a b hn (hg.wrap hz) (hg.bdd hz) (hf.wrap hz) (hf.bdd hz) e

lemma add_answer (hf : Strip w gate filmSeat.live f D)
    (a b : 𝓒) (z) :
    EqOn (answer n (a • g + b • f) z) (a • answer n g z + b • answer n f z) w.I := by
  by_cases hz : z ∈ dom
  · rw [answer_full hz, answer_full hz, answer_full hz]
    exact h.linear hn hg hf hz (fun _ _ => rfl)
  simp [answer_eq, hz, EqOn]

variable [Keeper] [Tuned]

/-- Answer lives on the same lines as the source, by linearity;
it inherits the uniform family charge. -/
lemma strip_answer : Strip w gate filmSeat.live (answer n g) (rate * C) := by
  rw [answer_eq]
  refine patch h.valid (h.pay.take hn hg.rate) ?_ ?_
  · intro z u hz s
    rw [(s.same hz.mem).scene_eq]
    simpa using h.linear hn hg hg hz (a := 1) (b := 0) (k := g u)
      (by simpa using hg.shift s)
  · intro z hz dark
    simpa using h.linear hn hg hg hz (a := 0) (b := 0) (k := g z)
      (by simpa using hg.mute dark)

end PlaysHere

/-!
## Listening to replay sources
-/

namespace Recut

-- Group lemmas by stage of crew setup.

variable [Keeper]
variable {w : Work}

/-- Source on a lane. -/
def track (g : Position → Source) : Position → Source :=
  dom.indicator (g ∘ filmSeat.base)

variable {g : Position → Source} {z : Position}

omit [Day] [Hall] [Act] [Encore] [Material.Farm] [LaunchLabels.Address] [InsertionBounds] in
lemma track_base (hz : z ∈ filmSeat.live) (e : filmSeat.base z = z) : track g z = g z :=
  (indicator_of_mem (show z ∈ dom from live_full hz) _).trans (congrArg g e)

omit [Recipe] [Marker] [Day] [Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [InsertionBounds] [Keeper] in
lemma track_at (t y) :
    g (filmSeat.base z) t y = filmSeat.field g (t, atXY z 0 y) := by
  change _ = g (filmSeat.base (atXY z 0 y)) t ((atXY z 0 y).2 17)
  rw [atXY_17, show filmSeat.base (atXY z 0 y) = filmSeat.base z from filmSeat.again ..]

/-- Controlled correction field from a global echo source. -/
def listen (g : Position → Source) (z : Position) : Fix :=
  let o := answer 1 (Scene.noDiv ∘ track g) z
  ⟨fun t y => (o t y).1, (o 0 0).2.2⟩

lemma listen_live (hz : z ∈ filmSeat.live) (e : filmSeat.base z = z) :
    listen g z = (scene z).response (g z) := by
  unfold listen
  rw [answer_full (live_full hz), Function.comp_apply, track_base hz e]
  rfl

variable {C : ℝ}

omit [Marker] [Material.Farm] [LaunchLabels.Address] [InsertionBounds] [Keeper] in
lemma feed (hg : Strip (cut w) false filmSeat.live (track g) C) :
    Strip (cut w) false filmSeat.live (Scene.noDiv ∘ track g) C :=
  hg.map (fun u => (u, 0)) rfl
    ((hg.rate.prod (.const _ 0)).mono (max_le le_rfl (by simpa using hg.rate.nonneg)))

/-!
## The plan for rewind
-/

/-- Restore a test of the rewound family to the full interval. -/
def restore (l : Scan Position) := { l with clear := stage }

variable {l : Scan Position}

omit [Marker] [Material.Farm] [LaunchLabels.Address] [InsertionBounds] [Keeper] in
lemma haze (hl : l ∈ (cut w).core.line) :
    l.clear = w.U ∧ ∀ a b h, ¬ l.hue a b h := by
  obtain ⟨_, ⟨_, _, rfl⟩, _, _, _, rfl⟩ := hl
  exact ⟨rfl, fun _ _ _ => id⟩

variable [Opened] [Location] [Capsular] [Tuned]
variable (r : Rewind w) {t : 𝓡} {v : Position}
include r

omit [Stage] [Gates] [Recipe] [InsertionBounds] [Keeper] [Opened] [Capsular] [Tuned] in
lemma part : Part w.U where
  sub := hours ▸ r.times
  start := (r.start.trans first_eq) ▸ r.ok.start
  stop := r.stop
  ord := r.ok.ord

omit [Stage] [Gates] [Recipe] [Keeper] [Location] [Capsular] [Tuned] in
lemma pet (hv : ‖w.cap v‖ < 1) : v ∈ (Ledger.pet L) first := by
  obtain ⟨c, hc, h⟩ := MovingDomain.cap_dilates linear _ hv
  have b := (Opened.pantry_ok false).cap _ Opened.ok.start (c • v)
    (r.widths (motion (le_of_lt h))).2
  rw [(epoch.ok.linear epoch.start).map_smul] at b
  show ‖L.cap first v‖ < 1
  trop [hc, b]

omit [Stage] [Gates] [Keeper] [Tuned] in
lemma span (ht : t ∈ w.U) : (cut w).arc t ⊆ plan.arc t := by
  intro d hd
  obtain ⟨c, hc, h⟩ := MovingDomain.exists_dilator (show ‖d‖ < radius w from hd)
  have a := (r.widths (tempo (show ‖c * d‖ ≤ radius w by rw [norm_mul]; exact h.le))).1
  apply epoch.ok.clock.small (stage_in ((part r).sub ht))
  trop [hc, a, (Opened.pantry_ok false).span _ (r.times ht)]

omit [Keeper] [Location] [Capsular] [Tuned] in
lemma up (hl : l ∈ (cut w).core.line) : restore l ∈ plan.core.line := by
  obtain ⟨_, ⟨_, hv, rfl⟩, _, hz, all, rfl⟩ := hl
  exact ⟨_, ProbeTest.near (pet r hv), _, hz, all, rfl⟩

omit [InsertionBounds] [Keeper] [Opened] [Capsular] [Tuned] in
lemma clear (hl : l ∈ (cut w).core.line) : l.clear ⊆ stage := (haze hl).1.symm ▸ (part r).sub

omit [Keeper] [Tuned] in
lemma restrict {f : Position → Cloth E} {C} (h : plan.core.Rate f C) :
    (cut w).core.Rate f C where
  nonneg := h.nonneg
  joint := NearlyInternalOn.mono h.joint fun _ hq => ⟨hq.1, (part r).sub hq.2.1, trivial⟩
  loops _ hz _ ht := h.loops _ hz _ ((part r).sub ht)
  bound _ hz _ ht := h.bound _ hz _ ((part r).sub ht)
  lines _ hl := ⟨fun _ ht => (h.lines _ (up r hl)).disc _ (clear r hl ht),
    (h.lines _ (up r hl)).glow⟩
  fare _ hz _ ht _ hd := h.fare _ hz _ ((part r).sub ht) _ (span r ht hd)

variable [Zoned]

omit [InsertionBounds] [Opened] [Capsular] [Tuned] in
lemma lot : dom ⊆ (cut w).lot :=
  fun _ hf => ⟨r.lanes hf.lane, trivial⟩

omit [Opened] [Capsular] in
lemma aura : w.Nice (fun q => Plan.pad q.2) :=
  r.cover ((Tuned.heading false).fits.nice Keeper.auras.nice)
    (fun _ h => indicator_of_mem h.2.2 _)
    (fun _ _ h => by_contra fun ne => h (Plan.full_pad ne).lane)

variable [GridOK] [WindingPlacement.Interlude] [Screen]
  [HarmonicTransfer.FarApart] [Lights] [Loom.MarkerTiming]

omit [Zoned] in
lemma valid : (cut w).core.Valid where
  arc _ ht _ hd := ⟨(through_arc ((part r).sub ht) (span r ht hd)).1, time r.ok ht hd⟩
  lines _ hl :=
    let h := Booth.ok.valid.lines _ (up r hl)
    { stays := h.stays
      dirs := h.dirs
      zero := h.zero
      ord := (haze hl).1.symm ▸ r.ok.ord
      sub := (haze hl).1.subset
      late := fun _ ht => (haze hl).1.symm.subset ht.1
      reach := .inl (haze hl).1
      prefix_ok := fun hh => ((haze hl).2 _ _ _ hh).elim }

/-- Rewind supports entry and exit too. Its only spatial tests
already occur (up to time restriction) in the full plan. -/
lemma ok : (cut w).OK where
  valid := valid r
  sub := lot r
  seam := (aura r).reg.ni.comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
    fun _ hz => ⟨r.ok.start, hz⟩
  move := by
    rintro _ _ _ hz ⟨_, hv, rfl⟩ hu
    exact move r.ok hz hv hu
  step := by rintro _ ⟨_, hv, rfl⟩; exact end_step (l := narrow _) (.near (pet r hv))
  clear := by rintro _ ⟨_, _, rfl⟩; exact Subset.rfl
  times := by rintro _ _ _ _ ⟨_, _, rfl⟩ h; exact h.elim
  override := by
    rintro _ ⟨_, hv, rfl⟩ a ha
    exact ⟨_, lt_of_le_of_lt (max_le_max le_rfl (xy_le _ _ ha)) hv, rfl⟩

/-- Source given on tape bases pays as a strip through the rewind. -/
lemma strip (h : filmSeat.Inks w g) (empty : filmSeat.EmptyAt w g) :
    ∃ C, Strip (cut w) false filmSeat.live (track g) C := by
  obtain ⟨C, b⟩ := charge r.ok h
  refine ⟨C, patch (valid r) ?_ ?_ ?_⟩
  · exact ((ok r).read b h.loops 0).congr (valid r)
      (fun _ _ _ _ => funext fun y => track_at _ y)
  · intro z u hf s t ht
    funext y
    simp only [Function.comp_apply, track_at]
    apply s.read hf.mem 0 y (fun x => filmSeat.field g (t, x)) _ (by simp)
    intro k
    simpa [SymbolAlgebra.ea, Banner.e] using h.loops k (t, atXY z 0 y)
      ⟨ht, (lot r hf).1, trivial⟩
  · intro z hf hz t ht
    have b : filmSeat.base z ∈ filmSeat.Bases w := ⟨(lot r hf).1, filmSeat.again ..⟩
    have hy : filmSeat.base z ∉ filmSeat.live :=
      fun e => hz ⟨hf.mem, live_of_place hf.mem e.2⟩
    exact funext (empty _ ⟨b, hy⟩ t ht)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {f : Position → Cloth E}

lemma rewind {gate A} (a : Strip (cut w) gate A f C) : filmSeat.Inks w f :=
  nice r.ok (a.issue (ok r)) (fun _ _ hq => a.loops _ _ hq)

/-!
## Replay
-/

variable [StationLaw] [MarkerLaw] [PantryAPI] [Cheque] [Haul.Shipper]
variable [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw]
variable [EdgeProfile] [Shaped] [Profiled] [Shelf] [Commissioned]

/-- Same family on the cut plan. -/
lemma mounted : (cut w).core.Mounted focus key scene where
  valid := valid r
  family :=
    let k := Booth.mounted.family
    ⟨k.focus, k.path.mono fun _ h => ⟨h.1, (part r).sub h.2⟩⟩
  run _ hf := Full.run (part r) hf
  clock _ hf _ ht := Booth.mounted.clock _ hf _ ((part r).sub ht)
  arcing _ hf _ ht _ hd := Booth.mounted.arcing _ hf _ ((part r).sub ht) _ (span r ht hd)
  glides _ hl :=
    let g := Booth.mounted.glides _ (up r hl)
    { focus := g.focus
      time := g.time
      temper := g.temper
      sees := ⟨fun _ ht => g.sees.disc _ (clear r hl ht), g.sees.glow⟩
      close _ ht _ hu :=
        let b := g.close _ (clear r hl ht) _ hu
        ⟨b.1, b.2.1, fun h => b.2.2 ⟨(part r).sub h.1, h.2⟩⟩
      sunk := g.sunk }
  rig _ hf := Full.rig hf
  direction := restrict r Booth.mounted.direction
  spin := restrict r Booth.mounted.spin
  frame := restrict r Booth.mounted.frame

variable [BatteryTheory] [VelocityTheory] [FamilyTheory]

lemma plays_cut : PlaysHere (cut w) :=
  ⟨valid r, FamilyTheory.pays (mounted r),
    Full.plays_on (part r) r.ok.open_U.uniqueDiffOn⟩

/-- Thus the corrected output is again admissible. -/
lemma ink (hg : Strip (cut w) false filmSeat.live (track g) C) : filmSeat.InkFix w (listen g) :=
  have strips := (plays_cut r).strip_answer le_rfl (feed hg)
  have coeff : Strip (cut w) false filmSeat.live (fun z _ _ => (listen g z).coeff) (rate * C) :=
    strips.snd.snd
  ⟨rewind r strips.fst, rewind r coeff,
    fun _ h _ ht y => congrFun (strips.fst.mute h.2 ht) y,
    fun _ h _ ht y => congrFun (coeff.mute h.2 ht) y⟩

attribute [local instance] record
variable [Antenna] [Loud]

omit r in
/-- Produce usable tape, replayable in other worlds. -/
lemma reel : Reel scene where
  negative hz h := negative ⟨hz, h⟩
  ink := Booth.ink
  blank := blank
  fix w r g hk empty := by
    obtain ⟨_, b⟩ := strip r hk empty
    refine ⟨_, ink r b, fun z h e => ?_⟩
    have hf := live_full h
    have l := (plays_cut r).plays hf
    have wrap := b.wrap hf
    have bdd := b.bdd hf
    rw [track_base h e] at wrap bdd
    rw [listen_live h e, duo_live h, Location.start]
    exact ⟨l.works wrap bdd, fun _ => l.cal wrap bdd⟩

end Recut
end PressureFeedback.ShearAmplifier.Apt.Booth

end

end OAI.MathematicalPhysics.NavierStokes
