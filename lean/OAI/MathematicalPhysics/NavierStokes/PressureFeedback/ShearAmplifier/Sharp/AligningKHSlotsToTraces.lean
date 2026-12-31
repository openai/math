module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Recipe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.TraceThroughApertureSlots
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield.CupMask
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Volley


open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set PortEnvironment MovingDomain Cadence NonlinearStack FinalInsertion
open scoped FastCol Matrix Matrix.Norms.Elementwise

section Interfaces
open BufferedCylinder (Day Hall)
variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [InsertionBounds] [Screen]
variable [Room] [Stage] [Gates] [Marker] [Apt.Recipe]

/-!
## Licenses and budgets

The normal slopes are as given by the marker. Doses come from
the recipe (through checks) and finally a slot still to be filled.
-/

/-- KH itinerary with the given final dose. -/
def roll (σ : Stop → 𝓡) : Stations :=
  fun z => (fun i =>
    (Marker.tilt (slot i.castSucc) (z.1 2), Apt.dose i z), σ z)

/-- Final strength budget/support. -/
def Budget (σ : Stop → 𝓡) : Prop :=
  ∀ z ∈ (flag false).S,
    ‖σ z‖ ≤ spn 1.062 ∧ (σ z ≠ 0 → Apt.Recipe.lit 14 z ≠ 0)

abbrev hall (j : Port) := arena (island j)

/-- The license requirements don't restrict the final dose; separately,
if that dose fits in budget, the full itinerary must be ordinary. -/
class Cheque : Prop where
  ordinary {σ} : Budget σ → ∀ j z, z.1 ∈ U j → (roll σ z).Ordinary
  check (σ) {j z} : z.1 ∈ U j → ∀ {i}, Apt.Recipe.lit i z ≠ 0 →
    ∃ s, Signed s (hall j) (roll σ) i z ∧ Apt.focus z = s.lens.focus z.1

/-!
## Trace through the slots

Through station islands: match the deformation to the sharp
trace. This includes the last KH slot (`i = 14`), without a seed.

Use `Align 0` (zero placeholder for final strength) through
the entry to the last slot; one can then change to any given
strength function and go one more step.
-/

section Slots
open DifferentialLayer

/-- Match a deformation pair on all port islands. -/
def Align (σ : Stop → 𝓡) (n : Fin 16) (F : DifferentialLayer.Defo Room.world.Sym) : Prop :=
  ∀ (j : Port) (z : Stop), z.1 ∈ U j → ∀ t ∈ stage,
    Room.world.pathF z F t = traceAt j z.1 (roll σ z) n t

abbrev normal (j) (z) := (roll 0 z).k (e j)

/-- A public normal symbol as needed by the through-slot test. -/
def Normal (i : I) (k : DifferentialLayer.Vec Room.world.Sym) : Prop :=
  ∀ (j : Port) (z : Stop), z.1 ∈ U j → ∀ t ∈ stage,
    Room.world.pathV z k t = normal j z i

/-- Aperture derivative match. -/
def Drive (σ : Stop → 𝓡) (i : I) (field : DifferentialLayer.Vec Room.world.Sym) : Prop :=
  ∀ (j : Port) (z : Stop), z.1 ∈ U j → ∀ t ∈ stage,
    Room.world.pathV z field t = (roll σ z).g i

/-- No tangent charge against beta. -/
def Prepared (i : I) (F : DifferentialLayer.Defo Room.world.Sym)
    (k : DifferentialLayer.Vec Room.world.Sym) : Prop :=
  ∀ z ∈ (flag false).S, Apt.Recipe.lit i z ≠ 0 →
    ∀ t ∈ Room.world.U,
      (Room.world.pathM z F.1 t).det = 1 ∧
      ∀ a b : AsymptoticVector3, Room.world.pathV z k t ⬝ᵥ a = 0 → Room.world.pathV z k t ⬝ᵥ b = 0 →
        a ⬝ᵥ (Room.world.pathM z (DifferentialLayer.beta F) t *ᵥ b) = 0

def HasMask (f : Stop → 𝓡) (χ : Room.world.Sym) : Prop :=
  ∀ p ∈ Room.world.S, χ (Room.world.here p) = f p.2

abbrev projectee (F : DifferentialLayer.Defo Room.world.Sym)
    (k : DifferentialLayer.Vec Room.world.Sym) :=
  F.1.adjugate.transpose *ᵥ k

/-- Match of the cup's intrinsic stroke on the same islands.
This retains both pieces needed to replay a scripted pass:
pointwise alignment and the aperture n-vector. -/
def Placement (σ : Stop → 𝓡) (i : I) (u : SingleAngleGeometry Room.world)
    (m : DifferentialLayer.Vec Room.world.Sym) : Prop :=
  ∀ (j : Port) (z : Stop), z.1 ∈ U j →
    let s := u.stroke m z
    let f := flashAt j z.1 (roll σ z) i
    Stroke.Match stage s f

/-- Handling slots. Not tied to any specific script: if the world
enters the slot with a pair matching the station traces,

* tangent charge vanishes on the through-mask;
* the projection guard is available given the filed data;
* a launch with matching normal and aperture succeeds, with the
  next pair and even the stroke matching.

The entry match doesn't care what final strength is used
(`Align.change`); we use zero as a convention in the first
two fields. -/
class Aligned : Prop where
  ready (i : I) {F k} : Align 0 i.castSucc F → Normal i k → Prepared i F k
  guards (i : I) {dark F k χ ψ} : Align 0 i.castSucc F → Normal i k →
    HasMask (Apt.Recipe.lit i) χ → HasMask (Apt.Recipe.buffer i) ψ →
    ((stock dark).test 0 0).B χ 0 → SymbolAlgebra.A.start χ = χ →
    DifferentialLayer.VPred (pantry dark).Ready (projectee F k) →
      Shield.Guards χ (projectee F k) (pantry dark) 0
  step (i : I) {σ} {u : SingleAngleGeometry Room.world} {m} : Align σ i.castSucc u.F →
    u.Good (score true) (slot i) →
    SingleAngleGeometry.Launch (score true) (slot i) m → u.small = 0 →
    Normal i u.k → Drive σ i (u.d ∘ m) →
      Align σ i.succ (u.F + u.offset m) ∧ Placement σ i u m

end Slots

/-!
## Entry geometry for the last slot

Through a port station `j`, last normal in mount coordinates. Use
`pre` and `stateOf` (sharp frame and clock). By `Align` the writer
sees exactly that frame through this station, even off the mask;
and so the clock computed from it agrees there too. This allows
through-era-width estimates.

Through-station comparisons move angles and space jointly at the
ledger rates at time t. Also shape regularity, assuming ledger and
sun regularity for `pre` (uses color priming; clock is a primitive).
-/

/-- Port positions. -/
abbrev cabin (j : Port) : Set Stop := U j ×ˢ univ

/-- Last-slot window (pantry on the port). -/
def window (j) :=
  (pantry false).ledger.restrict (stage ×ˢ cabin j)

abbrev stars (j) := Sky.over (cabin j) '' (pantry false).stars

abbrev pre (j) (z : Stop) (t) := (traceAt j z.1 (roll 0 z) 14 t).1

def stateOf (j) (z : Stop) := shapeAt j z.1 (roll 0 z)

/-- On the lit license. -/
structure Sparkle (j : Port) (z : Stop) : Prop where
  profile : Focused (Apt.focus z) (stateOf j z) late
  clock (t) : t ∈ stage → ‖(stateOf j z t).T‖ ≤ ShearAmplifier.cap 731 * bp ^ 2
  arc (t) : t ∈ stage → ∀ w ∈ (window j).clock.width t, Arcing (stateOf j z) t w
  pet (t) : t ∈ stage → ∀ v ∈ (Ledger.pet (window j)) t,
    Likes (stateOf j z t) (stateOf j (z + v) t) 1 ∧
    ‖(stateOf j (z + v) t).T - (stateOf j z t).T‖ ≤ bp ^ 2 / ShearAmplifier.cap 792 ∧
      (t ∈ late → Likes (stateOf j z t) (stateOf j (z + v) t) (ShearAmplifier.cap 792)⁻¹)

def FiledLit {E : Type} {E₀ : ℕ → Type} [NormedAddCommGroup E] [Model E E₀]
    [NormedSpace 𝓡 E] (j : Port) (f : Stop → 𝓡 → E) : Prop :=
  MovingDomain.HasLineExtensionBound (window j).sheet (fun p => f p.2 p.1) ∧
  ∀ s ∈ stars j, Lit s (fun p => f p.2 p.1)

/-- The shape at final KH slot entry. -/
class Capsular : Prop where
  epoch (j) : Epoch (window j) onset (pantry false).stop (stars j)
  dom (j) : (window j).clock.dom = stage
  width (j t) : t ∈ stage → ∀ w ∈ (window j).clock.width t, ‖w‖ ≤ spn (-1.084)
  period (j) : ∀ s ∈ stars j, s.color.period = dawn
  sunk (j) : ∀ z ∈ cabin j, ∀ t ∈ dawn,
    ‖(stateOf j z t).r‖ ≤ kp (-10) ∧
    ‖(stateOf j z t).T‖ ≤ kp (-10) ∧
    ‖(stateOf j z t).η - α₂⁻¹‖ ≤ kp (-10)
  lit (j) : ∀ z ∈ cabin j, Apt.Recipe.lit 14 z ≠ 0 → Sparkle j z
  regular (j) : FiledLit j (pre j) → FiledLit j (fun z t => Packed (stateOf j z t))

/-!
## Paying for port stations

After writing the KH slots. Read through the script deformations,
including rates. Require the dark-mode final dose in budget; require
the one-dimensional vertical ticket through the final lit mask.
-/

open Vertical
variable [Writer]

def lastDose := Apt.strengthAt (Writer.vowel 16)

/-- KH entry node to whole-script node (skips the first two slots). -/
def node (i : Fin 16) : Fin 18 := i.addNat 2

class Exhibit : Prop where
  budget : Budget lastDose
  align (n) : Align lastDose n (Writer.lead (node n))
  tuned (j) : ∀ x ∈ U j, ∀ θ, Apt.Recipe.lit 14 (x, θ) ≠ 0 →
    let pnl := Leader.panel (FinalInsertion.read Writer.lead) x
    Tuned Leader.watch (e j) (Marker.focus (x 2))
      (fun t y => pnl.G 17 (Panel.track θ y) t)
      (fun t y => pnl.B 17 (Panel.track θ y) t)

end Interfaces

lemma tick_mid [Scale] [Params] (i : Fin 14) (r : Master.Reed) :
    Master.gamma (Apt.tick i.castSucc) = 1 ∧
    r.slope (Apt.tick i.castSucc) = r.tilt (slot i.castSucc) := by
  let k := Apt.tick i.castSucc
  have l : 2 < k := by simp [k, Apt.tick, Fin.lt_def]
  have u : k < 17 := by simp [k, Apt.tick, Fin.lt_def]; omega
  constructor
  · simp (disch := omega) only [Master.gamma, ite_eq_right]
  · funext z
    simp (disch := omega) only [Master.Reed.slope, ite_eq_right, Apt.slot_tick]

section

wvariable Room Stage Gates Apt.Recipe

lemma budget : Budget 0 :=
  fun _ _ => ⟨by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le,
    fun h => (h rfl).elim⟩

end

section
wvariable Apt.Recipe Marker

omit [Params] in
lemma roll_cast (σ z i) : (roll σ z).dose i.castSucc = Apt.dose i z :=
  Address.dose_cast _ _

wvariable BufferedCylinder.Day BufferedCylinder.Hall Act Encore
  Material.Farm LaunchLabels.Address InsertionBounds Room

lemma Align.change {σ F} (i : I) (h : Align σ i.castSucc F) (σ') :
    Align σ' i.castSucc F :=
  fun j z hz t ht =>
    (h j z hz t ht).trans (congrFun (trace_before j z.1 (roll σ z) (roll σ' z) rfl i) t)

end

/-!
## Island appointments

Port islands fit inside the room. Conversely masks, including
the buffers, live on these islands. This is where the longitude
direction is fixed, giving exact scaled gradients even though the
phases are curved. Applies to the tick and the final probe.
-/

section Site

section
wvariable Location

lemma hours : Room.world.U = stage := Location.U

wvariable StationLaw

lemma space (j) : U j ⊆ Room.world.W := by
  rw [Location.W]
  exact Station.red

end

wvariable Location Stage Gates
variable {j : Port} {z : Stop}

section
wvariable Apt.Keeper
variable {i : I}

lemma buffer_support (hz : z ∈ (flag false).S) (h : Apt.Recipe.buffer i z ≠ 0) :
    z.1 ∈ yard 7.2 ∩ litPort 0.9 := by
  have c : z.1 ∈ Room.core := by
    by_contra hc
    exact h ((Apt.Keeper.buffers i).compact z hz hc)
  rw [Location.core] at c
  exact ⟨c.1.1, Apt.Keeper.port i z hz h⟩

wvariable Zoned

lemma buffer_port (hz : z ∈ (flag false).S) (h : Apt.Recipe.buffer i z ≠ 0) :
    ∃ j, z.1 ∈ U j := by
  have c := buffer_support hz h
  obtain ⟨j, hj⟩ := Zoned.has c.2
  exact ⟨j, yard_mono (by norm_num) c.1, hj⟩

lemma active_lane (hz : z ∈ (flag false).S) (h : Apt.Active i z) : z.1 ∈ FinalInsertion.lanes := by
  have lit := Apt.Keeper.lights_active i z hz h
  have buf := Apt.Keeper.nested i z hz (lit.trans_ne one_ne_zero)
  have p := buffer_support hz (buf.trans_ne one_ne_zero)
  exact Zoned.inset ⟨p.1, .inl p.2⟩

lemma live_lane (hz : z ∈ (flag false).S) (h : Apt.Live z) : z.1 ∈ FinalInsertion.lanes :=
  let ⟨a, ha, _, hb⟩ := h
  active_lane (i := 14) hz ⟨a, ha, hb⟩

lemma mask_port (hz : z ∈ (flag false).S) (h : Apt.Recipe.lit i z ≠ 0) :
    ∃ j, z.1 ∈ U j :=
  buffer_port hz ((Apt.Keeper.nested i z hz h).trans_ne one_ne_zero)

end

wvariable StationLaw

lemma site (hz : z.1 ∈ U j) : z ∈ (flag false).S := ⟨space j hz, trivial⟩

lemma place {t} (hz : z.1 ∈ U j) (ht : t ∈ stage) : (t, z) ∈ Room.world.S :=
  ⟨hours.symm ▸ ht, site hz⟩

section
wvariable Opened Marker Apt.Recipe

lemma align_root (σ) : Align σ 0 root := by
  intro j z hz t ht
  rw [traceAt, Address.film_zero, Address.rate_zero]
  exact Prod.ext (Opened.root_eq _ (place hz ht)) rfl

end

wvariable Tuned Master.Law Issued LongitudeLaw

lemma carrier (dark k) {t} (hz : z.1 ∈ U j) (ht : t ∈ stage) :
    Room.world.pathV z ((score dark).wave k) t =
      mk3 (Master.gamma k • e j) (issue.slope k (z.1 2)) := by
  have work := Master.Law.works _ Issued.ready
  have plateau : Stage.reed.axis =ᶠ[nhds (z.1 2)] fun _ => e j := by
    exact plateau_axis (island j) hz.2
  rw [← Issued.reed, ← work.sector k _ _ plateau]
  funext l
  have diag : (score dark).diag l = 1 := by
    simp [Score.diag, score, Banner.score]
  change ((score dark).wave k l) (Room.world.here (t, z)) = _
  rw [Score.wave, diag, mul_one]
  exact congrArg (Master.pitch k * ·)
    ((Tuned.heading dark).fits.grad_apply _ k l (place hz ht))

/-- Probe-wave normal at occupied islands. -/
lemma tuning_probe (dark) {j z t} (hz : z.1 ∈ U j) (ht : t ∈ stage) :
    Room.world.pathV z ((score dark).wave 18) t = probe • (GramTriple.mount (e j) α₂).kx := by
  rw [carrier dark _ hz ht, mount_kx (StationLaw.unit _), EW, ← mk3_smul, mul_zero]
  rfl

wvariable Apt.Recipe

lemma tuning (i : I) (dark) : Normal i ((score dark).wave (Apt.tick i)) := by
  intro j z hz t ht
  rw [carrier dark _ hz ht, normal]
  induction i using Fin.lastCases with
  | last => rfl
  | cast i =>
    have e := tick_mid i issue
    rw [Address.k_cast, e.1, e.2, one_smul]
    rfl

end Site

/-!
## Paying for all fired doses

Crucially: each angular voice is gated; a nonzero angular derivative
requires this gate to leave room for a signal. It therefore falls
under a lit mask. By Cheque, we have a stamp ― precisely the condition
for using the program geometry. We will be able to check guards
**before** realizing the last waveform.
-/

section Payments
wvariable FinalInsertion.Room Stage Gates Apt.Recipe Marker
variable {σ : Stop → 𝓡} {z : Stop}

section
wvariable Tuned Apt.Keeper

lemma dose_bill {i} (hz : z ∈ (flag false).S) (a : Apt.dose i z ≠ 0) :
    Apt.Recipe.lit i.castSucc z ≠ 0 := by
  refine (Apt.Keeper.lights_active _ z hz ?_).trans_ne one_ne_zero
  by_contra m
  let v := Banner.e (Apt.tick i.castSucc)
  have h := Apt.Keeper.voices i
  have e (t : 𝓡) : Apt.Recipe.voice i (z + t • v) = Apt.Recipe.voice i z := by
    rw [show z + t • v = (z.1, z.2 + t • v.2) from Prod.ext (by simp [v, Banner.e]) rfl]
    apply h.gated z hz (slot i.castSucc)
    by_contra off
    refine m ⟨_, fun k hk => ?_, off⟩
    have : k ≠ Apt.tick i.castSucc := by rintro rfl; exact hk (Apt.slot_tick _)
    simp [v, Banner.e, this]
  apply a
  have n := (Tuned.heading false).ok.open_S.mem_nhds hz
  have d := hasDerivAt_dirDerivWithin_line (h.reg.regAt n).diff v
  rw [Apt.dose, ← d.deriv, funext e, deriv_const, neg_zero]

lemma Budget.mask (h : Budget σ) (hz : z ∈ (flag false).S)
    {i} (a : (roll σ z).dose i ≠ 0) : Apt.Recipe.lit i z ≠ 0 := by
  induction i using Fin.lastCases with
  | last => exact (h z hz).2 a
  | cast i => exact dose_bill hz (by rwa [← roll_cast σ])

end

wvariable StationLaw Lights Cheque
variable {j : Port}

section
wvariable HarmonicTransfer.FarApart Haul.Shipper

lemma Budget.trace (h : Budget σ) (hz : z.1 ∈ U j) : TraceOK j z.1 (roll σ z) :=
  trace_ok j _ hz _ (Cheque.ordinary h _ _ hz)

end

wvariable Location Tuned Apt.Keeper Audience

/-- Licenses on the island, for any roll staying in budget. -/
lemma Budget.program (h : Budget σ) (j) : (hall j).Program (roll σ) where
  ready := Lights.ready _
  access := Audience.access _
  ordinary := Cheque.ordinary h j _
  licensed _ _ hz a := (Cheque.check σ hz (h.mask (site hz) a)).imp fun _ => And.left

end Payments

/-!
## The chosen dial on port islands

Rehearsal isolates KH: the Q dial over these islands does
not affect even the rate component of any of the KH frames,
including on the through apertures.
-/

open Vertical

wvariable StationLaw Location Agreement

lemma chosen_path {j} {z : Stop} {t i}
    (hz : z.1 ∈ U j) (ht : t ∈ stage) (hi : 2 ≤ i) :
    Room.world.pathF z (Chosen.flight.F i) t = Room.world.pathF z (Writer.lead i) t := by
  have away : z.1 ∉ buy := FinalInsertion.apart (mem_iUnion.mpr ⟨j, hz⟩)
  rw [Agreement.writing (space j hz) away i t (hours.symm ▸ ht),
    max_eq_left hi]

lemma chosen_read {j} {z : Stop} {t i}
    (hz : z.1 ∈ U j) (ht : t ∈ stage) (hi : 2 ≤ i) :
    FinalInsertion.read Chosen.flight.F i (t, z) = FinalInsertion.read Writer.lead i (t, z) :=
  chosen_path hz ht hi

wvariable Lights Exhibit

lemma chosen_tuned {j x θ} (hx : x ∈ U j) (h : Apt.Recipe.lit 14 (x, θ) ≠ 0) :
    let pnl := Leader.panel (FinalInsertion.read Chosen.flight.F) x
    Vertical.Tuned Leader.watch (e j) (Marker.focus (x 2))
      (fun t y => pnl.G 17 (Panel.track θ y) t)
      (fun t y => pnl.B 17 (Panel.track θ y) t) := by
  apply (Exhibit.tuned _ _ hx _ h).congr <;>
    simp only [Panel.G, Leader.panel] <;>
    intro t ht y <;> rw [chosen_read hx (Lights.watch ht) (by decide)]

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
