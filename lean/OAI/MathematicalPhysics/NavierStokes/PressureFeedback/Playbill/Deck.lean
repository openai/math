module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Certify
import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Deck for the early legs

Leg service and billing over the deep legs before a station on T1;
common to both EP and P. We use the pair bands on the disk.
One badge supports the whole deck, with the costliest depth to meet
being at the station itself.

* Input on a cut: a cast, issued through that cut.
* Returns: actors on each leg (each including a free-angle motion),
  and a single bill (charge for all those legs, independent of offsets).
  The charge agreement works provided support allows trimming to our
  common annular workspace.
* We gather the tickets here. The price for **extending** an issue is
  crucially quadratic in wavelength.

Main sections:
* setting and valid ledgers for the shows and Strip;
* the service deck for deep legs;
* pricing kinematics there;
* replay (`Air`).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback NonlinearStack Cadence
open SupplementaryPaths
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open Material (Farm)
open BufferedCylinder (Day Hall Signal)
open Return (Baseline)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching (Studio)
open HarmonicTransfer (FarApart)
open Filter
open scoped FastCol

/-!
## Stage setting through N

Collect consequences of depth, path timing and shelf geometry.
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [ReferenceMotion.Plate] [LaunchLabels.Address] [BufferedCylinder.Signal]

class Backdrop : Prop where
  roll : stageRoll.OK BufferedCylinder.aperture BufferedCylinder.scoreErr
  light : Lighting t1 light₁
  depth : GaugeLine t1 R₁ d₁
  lower {i} : i ≤ nodeN → PolarPhase.pr 420 ≤ R₁ i
  upper (t) : d₁ nodeN t ≤ PolarPhase.pr 421
  pair {i} : i < nodeN → ∀ t ∈ (LaunchDepth.Track.pairBand t1) i, R₁ i ≤ d₁ i t * PolarPhase.pr 300
  shelf : house ⊆ PortEnvironment.shelf
  inset : MovingDomain.Inset Address.disk PortEnvironment.shelf

namespace Backdrop

variable [Backdrop] {i : ℕ}

theorem middle : nodeN ≤ t1.m := roll.le

theorem last_le (hi : i ≤ nodeN) : i ≤ t1.m := hi.trans middle
theorem leg_lt (hi : i < nodeN) : i < t1.m := hi.trans_le middle

theorem one (hi : i ≤ nodeN) (t) : 1 ≤ d₁ i t :=
    depth.one_le (last_le hi) _

theorem disk : house ⊆ Address.disk :=
  shelf.trans <| inset.elim (fun _ h => h.2.1.trans h.2.2)

variable [FarApart]

theorem deep (hi : i ≤ nodeN) : PolarPhase.pr 418 ≤ R₁ i :=
  le_trans (by tfast) (lower hi)

end Backdrop

variable [Repinning.Base] [Reference.Laws] [Backdrop]

theorem matinee :
    Journey stageRoll house
      (yard 1) WindingPlacement.gate₁ Reference.potential Plate.y 0 0 :=
  Reference.Laws.journey.thru Reference.Laws.ok Backdrop.middle

end

theorem backdrop :
    WStep (FarApart Depth₁ GridOK Calendar Routes
      BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK
      Plate.OnScreen LaunchLabels.AddressOK)
      (: Backdrop) := by
  filter_upwards
  intros
  have mid : nodeN ≤ t1.m := GridOK.n.lt.le
  refine {
    roll := Roll.ok₁ mid
    light := lighting₁
    depth := Depth₁.line
    lower := fun hi => GridOK.n.lo.trans (Depth₁.gear.anti hi)
    upper := fun t => (Depth₁.line.ceiling mid t).trans (GridOK.n.hi.trans (by tfast))
    pair := ?_
    shelf := (yard_band (by norm_num)).trans PortEnvironment.Shelf.band
    inset := PortEnvironment.Shelf.inset
  }
  intro i hi t ht
  have hj := hi.trans_le mid
  rw [Depth₁.gear.step hj]
  exact mul_le_mul (Depth₁.line.pair Routes.routes₁ hj ht).1
    (Real.sqrt_le_iff.mpr ⟨by tfast, GridOK.timed₁.mesh.trans (by tfast)⟩)
    (Real.sqrt_nonneg _) (zero_le_one.trans (Depth₁.line.one_le hj.le t))

/-!
## Ledger validity

Fixed caps or cubic with depth: horizontal cap controls
the yard cost; depth stays constant through dial days.
-/

section
open Ports

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [FarApart]
  [Encore] [Act] [GridOK] [BufferedCylinder.Dates] [Calendar]
variable (L : PortEnvironment.Launch)

private theorem brief {t} (ht : t ∈ hours) : L.dial.span t < (PolarPhase.pr 320)⁻¹ :=
  (L.dial_brief ht).trans (by cases L <;> simp only [PortEnvironment.Launch.gap] <;> tfast)

variable [Material.Farm] [YardLaws] {i : ℕ}

private theorem box {h C : ℝ} (z : 𝓡 → ℝ) (hh : PolarPhase.pr 300 ≤ h)
    (hz : ∀ t, z t ∈ Icc h C) (same : ∀ {t s}, ‖s - t‖ < Cadence.collar → z s = z t) :
    (shutter L i h z).OK :=
  have pos : 0 < h := (Real.exp_pos _).trans_le hh
  have d := L.dial_ok
  have clk := d.screen t1 i
  { clock := clk
    time := fun hp => hp.1
    mem := fun {p q} hp e =>
      ⟨clk.mem hp.1 e.1, YardLaws.stable hp.2 <|
        ((StressInverse.cap_le pos (hz p.1).1).mp e.2.le).1.trans <|
          (inv_anti₀ (Real.exp_pos _) hh).trans (by tfast)⟩
    cap_eq := fun ht hs => congrArg (StressInverse.cap h) (same (d.same_collar ht.1 hs))
    linear := fun _ => StressInverse.cap_linear _ _
    upper := ⟨C, fun t _ v => (StressInverse.cap_upper pos (hz t).1 v).trans
      (mul_le_mul_of_nonneg_right (hz t).2 (norm_nonneg _))⟩
    lower := ⟨_, fun t _ v => StressInverse.cap_lower pos (hz t).1 v⟩ }

private theorem fixed {h z} (hh : PolarPhase.pr 300 ≤ h) (hz : h ≤ z) :
    (shutter L i h (fun _ => z)).OK :=
  box L _ hh (fun _ => ⟨hz, le_rfl⟩) (fun _ => rfl)

variable [Depth₁]

private theorem cubic {h z} (hi : i ≤ t1.m) (hh : PolarPhase.pr 300 ≤ h) (hz : h ≤ z) :
    (shutter L i h (fun t => z * d₁ i t ^ 3)).OK := by
  refine box L (C := z * R₁ i ^ 3) _ hh (fun t => ?_)
    (fun hs => congrArg (fun w => z * w ^ 3) (Depth₁.line.nearby hi hs))
  have hz0 : 0 ≤ z := (Real.exp_pos _).le.trans (hh.trans hz)
  have hd := Depth₁.line.one_le hi t
  exact ⟨hz.trans (le_mul_of_one_le_right hz0 (one_le_pow₀ hd)),
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hd) (Depth₁.line.ceiling hi t) _) hz0⟩

private theorem theatre : Theatre :=
  have p₁ : PolarPhase.pr 300 ≤ H := by tfast
  have p₂ : H ≤ Z := by tfast
  have da : ∀ k, PolarPhase.EP.plan.da k ≠ 0 := by
    rintro (k | k) <;> exact (cpowN_pos _).ne'
  have row0 (L : Chair) {i} (hi : i ≤ nodeN) : (shutter L i H (fun t => Z * d₁ i t ^ 3)).OK :=
    cubic L (hi.trans GridOK.n.lt.le) p₁ p₂
  have front0 (L : Chair) : (shutter L nodeN H (fun _ => Z)).OK :=
    fixed L p₁ p₂
  { dial := fun L => PortEnvironment.Launch.dial_ok L
    span := brief
    clock := fun L => L.dial_ok.screen t1
    fixed := fun L _ => fixed L
    cubic := fun L _ _ _ hi => cubic L hi
    desk_front := front0
    row := fun L _ hi => Ledger.OK.turn (row0 L hi) da
    front := fun L => Ledger.OK.turn (front0 L) da }

end

theorem stagehouse :
    WStep (YardLaws Depth₁ FarApart GridOK BufferedCylinder.Dates Calendar) (: Theatre) := by
  filter_upwards
  intros
  exact theatre

/-!
## Deep service

A `Deck` fixes badge data for issuing scripts on all early legs;
if `Open`, a single choice of players already delivers the service
on each issue (`earned`). `Open.play` also reads the right ticket on
deployment in the workspace (given support). To secure this,
check just `Tests`.
-/

section

variable [Scale]

/-- Stage badge parameters, through the station `m` (exclusive). -/
structure Deck (I : Type) (J : ℕ) where
  b : Banner I J
  m : ℕ
  d : ℝ
  H : ℝ
  p : ℝ

namespace Deck

variable {I : Type} {J : ℕ} [Fintype I] [DecidableEq I] (s : Deck I J)
variable [a : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [ReferenceMotion.Plate] [LaunchLabels.Address]

def badge : SupplementaryPaths.Badge where
  d := s.d
  H := s.H
  g := a.B 299
  p := s.p
  S := Address.disk
  K := PortEnvironment.shelf

abbrev Issue := s.badge.Issue s.b

/-- Use an ongoing service on each band. -/
def salon (i) := Studio.one.make (Studio.one.grow PortEnvironment.shelf)
  s.H s.p i (LaunchDepth.Track.pairBand t1 i)

open Classical in
def actor (i) :=
  if h : ∃ f, LayerMatching.Service (s.salon i) s.b f then choose h
  else fun _ _ => ⟨⟨0, 0, 0⟩, 0, 0, 0⟩

/-- Free-angle motion. -/
def action (i k c) := (s.actor i k c).Y

abbrev motion (i k c ξ) := sample s.b.theta ξ (s.action i k c)

abbrev pulse := LayerMatching.potential s.b

/-- Analytic issuance. -/
structure Trial (k : Node J) (c : 𝓡 → LayerMatching.Cast I J) : Prop where
  issue : ∀ z, ‖z‖ < 1 → s.Issue k (c z)
  π (x) : Disc (fun z => (c z).π x)
  m : ∀ i : Slot J, i.succ ≤ k → ∀ x ∈ s.b.S, Disc (fun z => (c z).m i x)

variable [BufferedCylinder.Signal] [Return.Baseline]

abbrev fee (i k c) :=
  (s.salon i).ticket (strip light₁ i) (s.actor i k c).h

def fees (k c) := extras s.m (fun i => s.fee i k c)

/-- Usable on every issue. -/
structure Open : Prop where
  station : s.m ≤ nodeN
  Hpos : 0 < s.H
  deep {i} : i ≤ s.m → s.d ≤ R₁ i
  pos : 0 < s.d
  blue {i} : i < s.m → (s.salon i).Blue t1 i WindingPlacement.gate₁ s.H (Studio.one.j i)
  office {i} : i < s.m → (s.salon i).Office (strip light₁ i)
  pass {i} : i < s.m → LayerMatching.Pass s.b (s.salon i)
  service {i} : i < s.m → LayerMatching.Service (s.salon i) s.b (s.actor i)
  valid {i k c} : s.Issue k c → i < s.m → LayerMatching.Valid (s.salon i) s.b k c
  clear {k c} : s.Issue k c → ∀ ξ, s.badge.Clear s.b k c ξ
  play {k c ξ K} : s.Issue k c → MovingDomain.Inset house K → Holds K (s.pulse k c ξ) →
    ∀ {i}, i < s.m →
      Hop t1 i (LaunchDepth.Track.pairBand t1 i) house K WindingPlacement.gate₁
        (s.pulse k c ξ) (s.motion i k c ξ) ∧
      charge house (s.motion i k c ξ) (strip light₁ i) = s.fee i k c

/-- Price and pitch tests for a deck. -/
structure Tests : Prop where
  station : s.m ≤ nodeN
  depth {i} : i ≤ s.m → s.d ≤ R₁ i
  lower : pr 303 ≤ s.H
  upper : s.H ≤ Real.exp s.p
  pays : Studio.Pays s.d s.p
  sub : s.b.W ⊆ house
  core : s.b.core ⊆ house
  horiz (i) : i ≠ 2 → ‖s.b.dx i‖ = s.H
  vert : ‖s.b.dx 2‖ ≤ s.d ^ 2
  warrant : LayerMatching.Warrant s.b s.d (a.B 299) s.p
  ticket : Ticket s.b s.d s.H

variable {s}

theorem Tests.activate [FarApart] [Backdrop] [YardLaws] [ReferenceMotion.Safety] [LayerMatching.Rates]
    [LayerMatching.ServiceTheory]
    (h : s.Tests) (v : Studio.one.Verified) : s.Open := by
  have backed := v.backed (z := s.badge) ⟨rfl, h.lower, h.upper, h.pays, Backdrop.inset⟩ subset_rfl
  have ready : s.badge.Ready s.b := {
    toCosts := backed.costs v
    sub := h.sub.trans Backdrop.disk
    core := h.core.trans Backdrop.shelf
    horiz_eq := h.horiz
    vert := h.vert
    warrant := ⟨_, le_rfl, h.warrant⟩
    ticket := h.ticket
  }
  have band {i} (hi : i < s.m) :=
    backed.band v (.pair (Backdrop.leg_lt (hi.trans_le h.station))) (h.depth hi.le)
  have supp {i} (hi : i < s.m) : Function.support (strip light₁ i) ⊆ (s.salon i).U :=
    fun _ => Backdrop.light.pair Backdrop.roll.toTimed (Backdrop.leg_lt (hi.trans_le h.station))
  have svc {i} (hi : i < s.m) : LayerMatching.Service (s.salon i) s.b (s.actor i) := by
    have offer : ∃ f, LayerMatching.Service (s.salon i) s.b f :=
      LayerMatching.ServiceTheory.offer (band hi).1.ok (ready.pass (band hi).2)
    rw [actor, dite_eq_left offer]
    exact Classical.choose_spec offer
  refine {
    station := h.station
    Hpos := ready.H_pos
    deep := h.depth
    pos := ready.d_pos
    blue := fun hi => (band hi).1
    office := fun hi => (band hi).1.office (Backdrop.light.mild_strip _) (supp hi)
    pass := fun hi => ready.pass (band hi).2
    service := svc
    valid := fun p hi => ready.valid (band hi).2 p
    clear := ready.clear
    play := ?_
  }
  intro k c ξ K p ins holds i hi
  have b := (band hi).1
  have e := (svc hi).play (ready.valid (band hi).2 p)
  have pose := e.pose ξ
  obtain ⟨hop, aura⟩ := (b.hop pose).trim (LaunchDepth.Track.ord_pairBand t1 i) Backdrop.disk
    (YardLaws.region _) ins holds
  exact ⟨hop, b.trimmed (Backdrop.light.mild_strip _) (supp hi) e.kept pose aura⟩

/-! ## The combined bill -/

variable {k l : Node J} {c c' : LayerMatching.Cast I J} {i : ℕ}

omit [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [BufferedCylinder.Signal] [Return.Baseline] in
theorem Issue.mono (p : s.Issue k c) (le : l ≤ k) : s.Issue l c :=
  ⟨p.base, p.loud.mono le⟩

namespace Open

variable (g : s.Open)
include g

theorem earned (p : s.Issue k c) (hi : i < s.m) :
    LayerMatching.Earned (s.salon i) s.b k c (s.actor i k c) :=
  (g.service hi).play (g.valid p hi)

theorem extends_issue (p : s.Issue k c) (le : l ≤ k) (hi : i < s.m) :
    LayerMatching.Upgrade (s.salon i) s.b l (s.actor i l c) (s.actor i k c) :=
  (g.service hi).upgrade le (g.valid (p.mono le) hi) (g.valid p hi)
    ⟨rfl, fun _ _ => rfl⟩

theorem recital {c} (p : s.Trial k c) (hi : i < s.m) :
    LayerMatching.Recital (s.salon i) s.b (fun z => s.actor i k (c z)) :=
  (g.service hi).recital ⟨fun z hz => g.valid (p.issue z hz) hi, fun x _ => p.π x, p.m⟩

theorem same (e : LayerMatching.Same k c c') : s.fees k c = s.fees k c' := by
  apply extras_congr
  intro i hi
  unfold fee
  rw [(g.service hi).same e]

theorem plot {c} (p : s.Trial k c) :
    Repinning.Bill.Plot (fun z => s.fees k (c z)) := by
  refine Repinning.Bill.Plot.sum (f := fun i z => s.fee i k (c z)) (Finset.range s.m) ?_
  intro i hi
  have hi := Finset.mem_range.mp hi
  exact (g.office hi).plot (fun z hz => (g.earned (p.issue z hz) hi).kept) (g.recital p hi).plot

variable [Repinning.Purses] {d : Ports.Dial} (hd : d.OK)
include hd

theorem cash (p : s.Issue k c) : Repinning.Cash d (s.fees k c) (1 / s.d) := by
  have u := Repinning.Purses.cash hd
  unfold fees
  apply u.sum (one_div_nonneg.mpr g.pos.le)
  intro i hi
  have hi := Finset.mem_range.mp hi
  exact u.mono ((g.office hi).cash hd (g.earned p hi).kept)
    (one_div_le_one_div_of_le g.pos (g.deep hi.le))

theorem upgrade (p : s.Issue k c) (le : l ≤ k) :
    Repinning.Cash d (s.fees k c - s.fees l c) (‖s.b.ell l‖ ^ 2 / s.d ^ 2) := by
  have u := Repinning.Purses.cash hd
  rw [fees, fees, ← extras_sub]
  apply u.sum (div_nonneg (sq_nonneg _) (sq_nonneg _))
  intro i hi
  have hi := Finset.mem_range.mp hi
  exact u.mono ((g.office hi).upgrade hd (g.earned (p.mono le) hi).kept (g.earned p hi).kept
    (g.extends_issue p le hi)) (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos g.pos _)
      (pow_le_pow_left₀ g.pos.le (g.deep hi.le) _))

end Open
end Deck

/-! ## Leg pricing through a shutter

On each leg the stage's widths suffice to file through a path ledger.
Only the vertical price needs to be compared with the depth gear.
-/

variable [a : Params]

abbrev beat := Real.exp (-a.S 209.5)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev slot (i) := LaunchDepth.Track.pairBand t1 i

wvariable Backdrop

variable {i : ℕ} {t : 𝓡}

lemma pair_screen (hi : i < nodeN) (ht : t ∈ slot i) : t ∈ (LaunchDepth.Track.screen t1) i :=
  Backdrop.roll.piece_screen (by rwa [Roll.leg hi])

lemma narrow [FarApart] [Theatre] (L : Chair) (hi : i < nodeN) (ht : t ∈ slot i)
    {w} (hw : w ∈ L.dial.width t) : ‖w‖ < beat :=
  have h := pair_screen hi ht
  lt_of_le_of_lt ((Theatre.clock L i).norm_le h hw) ((Theatre.span L h.1).trans (by tfast))

namespace Deck

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} (s : Deck I J)
variable [Return.Baseline]

abbrev stage (i) := (s.salon i).stage s.b

abbrev book (L i z) := Ledger.turn (shutter L i s.H z) s.b.da

abbrev band (i : ℕ) : Set (SymbolAlgebra.Pt I) := {p | p.1 ∈ slot i ∧ p.2.1 ∈ house}

abbrev page (L i z) := (s.book L i z).restrict (band i)

omit [Fintype I] [DecidableEq I] [Return.Baseline] in
lemma band_stage : band i ⊆ (s.stage i).S :=
  fun _ h => ⟨h.1, Backdrop.disk h.2, trivial⟩

namespace Open

variable {s} (g : s.Open) (hi : i < s.m)
include g hi

omit [Backdrop] in
lemma stage_ok : (s.stage i).OK :=
  (g.blue hi).ok.stage (g.pass hi)

variable {L : Chair} {z : 𝓡 → ℝ}

omit [Backdrop] in
private lemma cap_price (vert : Studio.one.j i ≤ z t) (v) :
    ‖(s.stage i).cap v‖ ≤ ‖(s.book L i z).cap t v‖ := by
  refine max_le_max ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => ?_)) le_rfl
  have b := g.blue hi
  have pos : 0 < z t :=
    (pow_pos (g.pos.trans_le (g.deep hi.le)) 2).trans_le (b.lower.trans vert)
  apply le_trans _ (norm_le_pi_norm _ j)
  change ‖(s.salon i).dx j * _‖ ≤ ‖StressInverse.cap _ _ _ _‖
  rw [norm_mul, StressInverse.cap, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split_ifs with e
  · rw [e, b.vert, Geo.norm_rod pos]; exact vert
  · rw [b.horiz _ e, Geo.norm_rod g.Hpos]

end Open

/-- Buying temporal arcs along one leg, from a particular chair. -/
structure Lens (L : Chair) (i : ℕ) (z : 𝓡 → ℝ) : Prop where
  ready : s.Open
  early : i < s.m
  ok : (s.book L i z).OK
  vert : ∀ t ∈ slot i, Studio.one.j i ≤ z t

namespace Lens

variable {s} {L : Chair} {z : 𝓡 → ℝ} (l : s.Lens L i z)
include l

omit [Backdrop] in
lemma stage_ok : (s.stage i).OK := l.ready.stage_ok l.early

variable [FarApart] [Theatre]

lemma stay (ht : t ∈ slot i) {u} (h : L.dial.clock.same t u) : u ∈ slot i :=
  have hi := Backdrop.leg_lt (l.early.trans_le l.ready.station)
  ((Theatre.dial L).pairBand Backdrop.roll.season hi).mem ht h

lemma page_ok : (s.page L i z).OK :=
  have sub : band i ⊆ (s.book L i z).dom :=
    fun _ h => ⟨pair_screen (l.early.trans_le l.ready.station) h.1, h.2⟩
  l.ok.restrict sub (fun _ _ h e => ⟨l.stay h.1 e.1, (l.ok.mem (sub h) e).2⟩)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {f g : SymbolAlgebra.Pt I → X} {A : ℝ}

/-- A jet bound on the stage buys passage on this leg through `L`. -/
lemma priced (reg : RegularOn f (s.stage i).S)
    (jet : ∀ q ∈ (s.stage i).S, JetBound (s.stage i).dirs f q A) :
    MovingDomain.LineExtensionBound (s.page L i z) f A := by
  have sub := s.band_stage (i := i)
  have pos : 0 ≤ A := by
    obtain ⟨x, hx⟩ := l.stage_ok.ne
    exact (jet (_, x, 0) ⟨l.stage_ok.start, hx, trivial⟩).nonneg
  refine l.page_ok.sheet.of_cjet ?_ pos (reg.mono sub) (fun _ h => jet _ (sub h))
  intro q hq v d
  have iN := l.early.trans_le l.ready.station
  have ht := pair_screen iN hq.1
  rcases d with ⟨e, h⟩ | ⟨e, h⟩
  · obtain ⟨c, hc, r'⟩ := MovingDomain.exists_dilator (narrow L iN hq.1 h)
    refine ⟨c, hc, (norm_smul c v.1).le.trans r'.le, ?_⟩
    simp [e, World.cap]
  · obtain ⟨c, hc, r'⟩ := MovingDomain.cap_dilates (l.ok.linear ht) _ h
    exact ⟨c, hc, by simp [e, Real.exp_nonneg],
      (l.ready.cap_price l.early (l.vert _ hq.1) _).trans (le_of_lt r')⟩

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (now)

abbrev price (A : ℝ) := max A (A / beat)

/-- Through a lens, *value* differences pay for kinematic differences:
interpolate on the whole stage, then zoom in. -/
lemma kinematic (hf : (s.stage i).Nice f) (hg : (s.stage i).Nice g)
    (d : ∀ q ∈ (s.stage i).S, ‖f q - g q‖ ≤ A) :
    LineExtensionBound (s.page L i z)
      (RP.now f - RP.now g) (price A) := by
  have sub := hf.sub hg
  have jet (q) := sub.rebind l.stage_ok d (p := q)
  have vel : MovingDomain.LineExtensionBound (s.page L i z)
    (MovingDomain.dot (f - g)) (A / beat) := by
    obtain ⟨a, hne, e⟩ := MovingDomain.exists_billet (show 0 < beat from Real.exp_pos _)
    rw [← e]
    refine l.priced (sub.reg.timeDot l.stage_ok.open_S)
      (fun q hq => (jet q hq).dirDerivWithin_of_smul_mem hne ?_)
    simp [World.dirs, World.cap]
    exact e.le
  refine ((l.priced sub.reg jet).prod vel).congr (fun q hq => ?_)
  have m := l.stage_ok.open_S.mem_nhds (s.band_stage hq)
  exact Prod.ext rfl ((hf.reg.regAt m).cdr.dirDerivWithin_sub (hg.reg.regAt m).cdr _).symm

end Lens

omit [Return.Baseline] in
theorem tag {k c}
    (W : house ⊆ s.b.W)
    (h : LayerMatching.Earned (s.salon i) s.b k c (s.actor i k c)) :
    s.b.Tag (slot i ×ˢ house) (s.action i k c) where
  loops t x hx θ j := by
    have e := h.playedY.loops j (t, x, θ) ⟨hx.1, Backdrop.disk hx.2, trivial⟩
    simpa [action, SymbolAlgebra.ea] using e
  gate t x hx := h.playedY.gated t hx.1 x (W hx.2)

end Deck

end

/-!
## Broadcasting from the station

Replay through a deck. Only need station and launch fixed: match on
the legs, then split bills. We can use any matching journey,
e.g. from a previous deployment. Given only a station run we get a
journey from the same deck, by stitching on its early legs.
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
abbrev airing (m : ℕ) : Roll := ⟨t1, m⟩

/-- Deploy piece j at time t. -/
structure Pane (m i j : ℕ) (t : 𝓡) : Prop where
  station : m ≤ nodeN
  le : i ≤ j
  end_ : j ≤ m
  at_ : t ∈ (airing m).patch i j

variable {m i j : ℕ} {t : 𝓡}

lemma Pane.band (w : Pane m i j t) : t ∈ (airing m).piece j := Roll.patch_piece w.at_

wvariable Backdrop

lemma air_route (h : m ≤ nodeN) : (airing m).OK BufferedCylinder.aperture BufferedCylinder.scoreErr :=
  Backdrop.roll.thru h

lemma cover (h : m ≤ nodeN) (hi : i ≤ m)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) : ∃ j, Pane m i j t :=
  let ⟨_, a, b, c⟩ := (air_route h).cover hi ht
  ⟨_, h, a, b, c⟩

namespace Pane

variable (w : Pane m i j t)
include w

lemma screen : t ∈ (LaunchDepth.Track.screen t1) i :=
  (air_route w.station).patch_screen w.le w.end_ w.at_

lemma parallel : d₁ i t = d₁ j t := by
  rcases w.le.eq_or_lt with rfl | h
  · rfl
  have suffix := Roll.patch_suffix h w.at_
  exact Backdrop.depth.same w.le ((air_route w.station).le_m w.end_) suffix

lemma stay [FarApart] [Theatre] (L : Chair) {u} (hu : L.dial.clock.same t u) :
    Pane m i j u :=
  have d := Theatre.dial L
  ⟨w.station, w.le, w.end_, Roll.patch_local w.at_
    (d.same_hours w.screen.1 hu) (d.same_collar w.screen.1 hu)⟩

end Pane

end

namespace Deck

variable [Scale] [Params] {I : Type} {J : ℕ} [Fintype I] [DecidableEq I]
variable (s : Deck I J) [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [Plate] [Address] [BufferedCylinder.Signal] [Return.Baseline]
variable [Repinning.Base]

abbrev roll := airing s.m

/-- A replay, given station film `Z`; deploy on journey `Y`. -/
structure Air (k c ξ) (Z : SupplementaryPaths.Motion) (K : Set AsymptoticVector3)
    (Y : ℕ → SupplementaryPaths.Motion) (x f) : Prop where
  journey : Journey s.roll house K WindingPlacement.gate₁ (s.pulse k c ξ) Y x f
  station : EqOn (Y s.m) Z (LaunchDepth.Track.screen t1 s.m ×ˢ house)
  leg {i} : i < s.m → EqOn (Y i) (s.motion i k c ξ) (slot i ×ˢ house)
  bill : charge house (Y 0) (light₁ 0) = charge house Z (light₁ s.m) + s.fees k c

variable {s} {k : Node J} {c : LayerMatching.Cast I J} {ξ : I → 𝓡} {K : Set AsymptoticVector3}
variable {Y films : ℕ → SupplementaryPaths.Motion}
  {Z f : SupplementaryPaths.Motion} {x : Repinning.Pack}

wvariable Backdrop

omit [Repinning.Base] in
lemma Open.route (r : s.Open) : s.roll.OK BufferedCylinder.aperture BufferedCylinder.scoreErr :=
  air_route r.station

lemma Air.agrees (a : s.Air k c ξ Z K Y x f) (r : s.Open)
    (final : films s.m = Z)
    (early : ∀ i < s.m, films i = s.motion i k c ξ)
    {i j} (le : i ≤ j) (hj : j ≤ s.m) :
    EqOn (Y i) (films j) (s.roll.patch i j ×ˢ house) := by
  refine (r.route.patch_eq a.journey.sync le hj).trans
    (EqOn.mono (prod_mono Roll.patch_piece subset_rfl) ?_)
  rcases hj.eq_or_lt with rfl | h
  · rw [final]
    exact a.station.mono (prod_mono s.roll.station.subset subset_rfl)
  · rw [Roll.leg h, early j h]; exact a.leg h

wvariable Warranty FarApart NearlyInternal.ColKernelTheory HarmFrame

variable (r : s.Open) (p : s.Issue k c)
include r p

lemma Open.replay (y : Journey s.roll house K WindingPlacement.gate₁ (s.pulse k c ξ) Y x f)
    (final : EqOn (Y s.m) Z (LaunchDepth.Track.screen t1 s.m ×ˢ house)) :
    s.Air k c ξ Z K Y x f := by
  have b := y.tour le_rfl
  have play {i} (h : i < s.m) := r.play p b.inset (b.tight y.holds) h
  have lt {i} (h : i < s.m) : i < t1.m := h.trans_le r.route.le
  have e {i} (h : i < s.m) :=
    ((y.cast r.route).leg h).replay_pair (play h).1 Warranty.one (lt h)
      ((r.clear p ξ).pattern.mono (r.deep h.le)) y.holds y.holds
  refine ⟨y, final, fun h _ hx => (e h).2 ⟨hx.1, hx.2, hx.2⟩, ?_⟩
  have z : charge house Z (light₁ s.m) = charge house (Y s.m) (light₁ s.m) :=
    charge_congr fun _ ht ne =>
      b.aura_eqOn subset_rfl b.time.isOpen final.symm
        ⟨ht, Backdrop.light.path r.route.laws r.route.le ne⟩
  rw [z]
  refine (y.split r.route Backdrop.light).congr (fun i h => ?_)
  exact Eq.trans (charge_congr fun _ _ ne =>
    (e h).1 (Backdrop.light.pair Backdrop.roll.toTimed (lt h) ne)) (play h).2

lemma Open.join (wk : Wake s.roll x) (lt : Late s.roll house f)
    (holds : SupplementaryPaths.Holds house (s.pulse k c ξ))
    (station : Tour t1 s.m house K WindingPlacement.gate₁ (s.pulse k c ξ) Z x f)
    (final : films s.m = Z)
    (early : ∀ i < s.m, films i = s.motion i k c ξ) :
    s.Air k c ξ Z K (s.roll.join films) x f := by
  have cast : SupplementaryPaths.Cast s.roll house K WindingPlacement.gate₁
    (s.pulse k c ξ) films x f := by
    refine ⟨holds, wk, lt, show Tour _ _ _ _ _ _ (films s.m) .. from final.symm ▸ station,
      fun {i} hi => ?_⟩
    rw [early i hi]
    exact (r.play p station.inset (station.tight holds) hi).1
  have mt := cast.match_neighbors r.route Warranty.one (r.clear p ξ).pattern
    Backdrop.disk (fun _ => r.deep)
  rw [← final]
  have joined := r.route.join_piece (mt.mono (Nat.zero_le _)) le_rfl
  exact r.replay p (cast.join r.route mt)
    (joined.mono (prod_mono s.roll.station.symm.subset subset_rfl))

end Deck
end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
