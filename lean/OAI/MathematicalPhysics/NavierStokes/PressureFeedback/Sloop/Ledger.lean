module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Flow.Param
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Proof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.SloopItinerary
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The solver along its itinerary

Paper III RX.e. Here is the algorithm (`logbook` on each leg). We
earn our receipts first separately on each leg, paying forward our
working capital at the seams:
* momentum and slip;
* volume;
* and, separately, variation along a disc in the initial wax.

We don't need uniqueness across the overlaps to cash any of these
receipts, aside from the separate ball/listener argument. We'll
deduce agreement across the overlaps in the second half, glue
and cash everything on the whole launch path.

* `Session.balance`: carrying from one leg to the next
* `Session.dive`: matching the through-ball replacement
* `Session.seam`, `Session.crossing`, `Testing.plot`: progress on the individual legs
* `Session.glue`: matching solutions on the overlaps (use the restart law for momentum)
* `Session.lands`: Euler on each leg in the glued placement
* `Seed.run`, `Testing.family`, `solved`: conclusions
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

lemma coincide
    {A B V W Ω Y Z}
    (g : Crossing A V Ω Y)
    (h : Crossing B W Ω Z)
    (he : EqOn W V (A ∩ B))
    {a x} (ha : a ∈ A ∩ B) (hx : x ∈ Ω) (e : Z (a, x) = Y (a, x))
    {t} (ht : t ∈ A ∩ B) :
    Z (t, x) = Y (t, x) :=
  g.agree hx (g.ord.inter h.ord) inter_subset_left
    (((h.traj hx).mono inter_subset_right).congr_field (fun _ m => by rw [he m])) ha e ht

lemma deriv_match {D : Set 𝓡} {t : 𝓡} {f g : 𝓡 → AsymptoticVector3}
    {V : AsymptoticVector3 → AsymptoticVector3}
    (d : IsOpen D) (ht : t ∈ D) (h : HasDerivAt f (V (f t)) t) (e : EqOn g f D) :
    HasDerivAt g (V (g t)) t := by
  rw [e ht]
  exact h.congr_of_eventuallyEq (e.eventuallyEq_of_mem (d.mem_nhds ht))

open Metric

-- Internal proof; we work in the fixed Piece/WStep context of the solver.

variable [p : Params]
  {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J}

structure Capital (I : Type) where
  m : State I
  w : State I

abbrev Impulse (I : Type) := VorticityClearance.Field I 𝓡

wvariable Day Act Encore Hall LaunchLabels.Address
  LaunchDepth.Cabinet Interlude Material.Farm

def request (f : Impulse I) (c : Capital I) : Order I :=
  ⟨f, 1, c.m⟩

/-- Initial data of leg k (in resetting labels). -/
def cash (f : Impulse I) (i : ℕ) : ℕ → Capital I
  | 0 => ⟨0, 0⟩
  | k+1 =>
    let c := cash f i k
    let o := request f c
    ⟨slice (history (part i k) o) (reel.cut k),
     slice (slip (part i k) o c.w) (reel.cut k)⟩

def order (f : Impulse I) (i k : ℕ) := request f (cash f i k)

/-- Slip trajectory on leg k. -/
def wake (f : Impulse I) (i k : ℕ) :=
  slip (part i k) (order f i k) (cash f i k).w

/-- Slipped resetting trajectory. -/
def ghost (f : Impulse I) (i k : ℕ) :=
  reroute (part i k) (wake f i k)

/-- Through-ball replacement. -/
def raft (f : Impulse I) (i j : ℕ) :=
  floatBall (atSea j) (reel.play j) (order f i (j + 1))

open Classical in
/-- The motion on leg k. -/
def logbook (f : Impulse I) (i : ℕ) : ℕ → Scroll I
  | 0 => ghost f i 0
  | j+1 => if j ∈ reel.dipSteps then cross j (wake f i (j + 1)) (raft f i j)
           else ghost f i (j + 1)

abbrev breezeOf (f : Impulse I) (i k : ℕ) :=
  current (part i k) (order f i k)

variable {f : Impulse I} {i j k : ℕ}

omit [LaunchLabels.Address] [LaunchDepth.Cabinet] [Material.Farm] in
lemma Index.split (h : Index i k) :
    (¬ Diving k) ∨ (i = t2.m ∧ ∃ j, k = j+1 ∧ j ∈ reel.dipSteps) := by
  cases k with
  | zero => exact Or.inl False.elim
  | succ j =>
    by_cases d : Diving (j + 1)
    · exact Or.inr ⟨h.sea.1, j, rfl, d⟩
    · exact Or.inl d

omit [Fintype I] [DecidableEq I] in
lemma dry (d : ¬ Diving k) : logbook f i k = ghost f i k := by
  cases k with
  | zero => rfl
  | succ _ => exact ite_eq_right d

wvariable ReferenceMotion.Plate

structure Seed (b : Banner I J) (f : Impulse I) : Prop where
  named : Named b
  wax : LaunchBounds b f

/-- On leg k of the launch with wax impulse f. -/
structure Session (b : Banner I J) (f : Impulse I) (i k : ℕ) : Prop
    extends Seed b f, Index i k

omit [LaunchDepth.Cabinet] in
lemma Session.prev (h : Session b f i (k + 1)) : Session b f i k := ⟨h.toSeed, h.toIndex.prev⟩

omit [LaunchDepth.Cabinet] in
lemma Seed.attach (s : Seed b f) (h : Index i k) : Session b f i k := ⟨s, h⟩

wvariable Recorded GridOK Depth₂ Routes Almanac Ready₂ HarmonicTransfer.FarApart
wvariable ArcOK Optics YardLaws
wvariable LaunchLabels.AddressOK ReferenceMotion.Plate.OnScreen
variable [NearlyInternal.ColKernelTheory]

namespace Session

variable (h : Session b f i k)
include h

section

omit [ArcOK]

lemma balance :
    Ready b (part i k) (order f i k) ∧
    Stowed b (part i k).Z (part i k).R (cash f i k).w := by
  induction k with
  | zero =>
    have a := h.chart.afloat
    exact ⟨⟨h.named, a, h.wax, show ‖(1 : 𝓡)‖ ≤ _ by rw [norm_one]; tfast,
      Charged.zero a.pos⟩, Stowed.zero a.pos⟩
  | succ k ih =>
    obtain ⟨rfl, l⟩ := h.sea
    obtain ⟨r, d⟩ := ih h.prev
    have t := stop_mem l.le
    have pos := h.chart.afloat.pos
    have m := (r.push_manifest.spent t).mono pos h.cost
    have w := ((r.slip_manifest d).spent t).mono pos h.cost
    rw [bridgeZ] at m w
    exact ⟨⟨h.named, h.chart.afloat, h.wax, r.feedback, m⟩, w⟩

lemma ready : Ready b (part i k) (order f i k) := h.balance.1

lemma stow : Stowed b (part i k).Z (part i k).R (cash f i k).w := h.balance.2

lemma carried : Carried b (part i k) (wake f i k) :=
  (h.ready.slip_manifest h.stow).toFunded

lemma spent {t} (ht : t ∈ dates i k) :
    Stowed b (part i k).Z (part i k).R (slice (wake f i k) t) :=
  h.carried.spent ht

end

omit h [ArcOK] in
lemma slope (s : Session b f t2.m k) {t} (ht : t ∈ dates t2.m k) :
    Slope (slice (wake f t2.m k) t) := by
  induction k generalizing t with
  | zero => exact s.ready.slope s.stow (bridgeZ _) Slope.zero _ ht
  | succ k ih =>
    exact s.ready.slope s.stow (bridgeZ _) (ih s.prev (stop_mem s.sea.2.le)) _ ht

end Session

/-- Leg in order: a regular system of trajectories for the actual current.
We earn this both for `ghost` and for `logbook`. -/
structure Floats (f : Impulse I) (i k : ℕ) (Y : Scroll I) : Prop where
  reg : RegularOn Y (dates i k ×ˢ stage I)
  size : ∀ x ∈ dates i k ×ˢ stage I, ‖Y x‖ ≤ 1
  ode (σ) (x) : x ∈ workspace → ∀ t ∈ dates i k,
    HasDerivAt (fun s => Y (s, σ, x)) (breezeOf f i k σ t (Y (t, σ, x))) t

variable [HarmCol]

omit [ArcOK] in
lemma Floats.crosses {Y} (g : Floats f i k Y) (h : Session b f i k) (σ) :
    Crosses (dates i k) (breezeOf f i k σ) workspace (sectionAt Y σ) where
  weather := h.ready.weather h.chart.reg σ
  dates := h.chart.afloat.time.op.isOpen
  ord := h.chart.afloat.time.ord
  room := work_open.isOpen
  reg := g.reg.comp (RegularOn.id.fst.prod ((RegularOn.const σ).prod RegularOn.id.snd))
    (fun _ m => ⟨m.1, trivial, m.2⟩)
  ode ht hx := g.ode σ _ hx _ ht

namespace Session

variable (h : Session b f i k)
include h

omit [HarmCol] in
lemma course : OnCourse b (part i k) (ghost f i k) :=
  (Helm.reset h.named h.chart.afloat h.carried).course

omit [HarmCol] in
lemma ghostFloats : Floats f i k (ghost f i k) where
  reg := h.course.reg
  size := h.course.size
  ode σ := h.ready.rides h.stow σ rfl

omit h
section
variable (s : Session b f t2.m (j + 1)) (d : j ∈ reel.dipSteps)
include s d

omit [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma skiff : Skiff (atSea j) (reel.play j) neckL :=
  skiffDive s.sea.2 d s.chart.afloat

omit [ArcOK] in
lemma raftCross (σ) :
    Crossing (reel.band j) (breezeOf f t2.m (j + 1) σ) lee (raft f t2.m j) :=
  Cabin.crossing (s.skiff d) s.ready σ

/-- In particular: quietness locks the end map (`stop`), and trajectory
uniqueness guarantees agreement through the ball (`transport`). -/
lemma sound : SoundSide j (wake f t2.m (j + 1)) (raft f t2.m j) where
  tame := Cabin.tame (s.skiff d) s.ready
  det ht hx := (congrArg norm ((s.raftCross d 0).vol ht hx)).trans (norm_one)
  close := Cabin.close (s.skiff d) s.ready
  inj ht := ((s.raftCross d 0).bare ht).inj
  start := Cabin.start (s.skiff d) s.ready
  stop := by
    obtain ⟨_, _, m⟩ := Recorded.quiet d
    exact mutedEnd (s.skiff d) s.ready rfl (sea_right s.sea.2) m
  transport := by
    rintro _ t ht ⟨σ, x⟩ hx g
    have a := s.ghostFloats.crosses s σ
    exact (s.raftCross d σ).agree g a.ord Subset.rfl (a.traj hx.2)
      s.chart.afloat.time.start (Cabin.start (s.skiff d) s.ready g).symm ht

lemma dive : Helm.Dive b j (wake f t2.m (j + 1)) (raft f t2.m j) :=
  ⟨s.skiff d, d, s.named, s.carried, s.sound d⟩

lemma dipped : OnDip b j (wake f t2.m (j + 1)) (raft f t2.m j) (logbook f t2.m (j + 1)) := by
  rw [logbook, ite_eq_left d]
  exact (s.dive d).sail

lemma dipFloats : Floats f t2.m (j + 1) (logbook f t2.m (j + 1)) where
  reg := (s.dipped d).reg
  size := (s.dipped d).size
  ode σ x hx t ht := by
    have open_ := s.chart.afloat.time.op.isOpen
    rcases (s.dipped d).traj (σ, x) ⟨trivial, hx⟩ with e | ⟨y, hy, e⟩
    · exact deriv_match open_ ht (s.ghostFloats.ode σ x hx t ht) (fun _ m => e _ m)
    · exact deriv_match open_ ht ((s.raftCross d σ).ode ht hy) (fun _ m => e _ m)

end

include h

lemma floats : Floats f i k (logbook f i k) := by
  rcases h.split with dry' | ⟨rfl, j, rfl, d⟩
  · rw [dry dry']
    exact h.ghostFloats
  · exact h.dipFloats d

/-- Through active sources. -/
lemma source {t} (ht : t ∈ dates i k) (σ x) (hx : x ∈ sparkCore) :
    logbook f i k (t, σ, x) = ghost f i k (t, σ, x) := by
  rcases h.split with dry' | ⟨rfl, j, rfl, d⟩
  · rw [dry dry']
  · exact (h.dipped d).agree ht σ x ⟨spark_work hx, spark_lanes hx⟩

end Session

/-- Receipts at a time. -/
structure Earned (b : Banner I J) (i : ℕ) (t : 𝓡) (Y : Yaw I → Path) : Prop where
  wear (σ τ) : Wear workspace i (Y σ) (Y τ) t
  tack : Tack b front i Y t

namespace Session

lemma earned (h : Session b f i k) {t} (ht : t ∈ dates i k) (fit : Fit k t) :
    Earned b i t (sectionAt (logbook f i k)) := by
  rcases h.split with d | ⟨rfl, j, rfl, d⟩
  · rw [dry d]
    have c := h.chart.calm d _ ht
    exact ⟨h.course.wear c, h.course.tack c⟩
  · have g := h.dipped d
    exact ⟨g.wear ht (fit d), g.tack ht⟩

omit [HarmCol] in
lemma nearHarbor (h : Session b f i 0) {t} (ht : t ∈ dates i 0)
    (σ x) (hx : x ∈ workspace) :
    Near (sectionAt (logbook f i 0) σ) (part i 0).S t x (d₂ true i t) :=
  h.course.near (h.chart.calm False.elim _ ht) σ x hx true

lemma nearSea (h : Session b f t2.m (j + 1)) {t} (ht : t ∈ reel.band j)
    (σ c x) (hx : x ∈ workspace ∩ lanes c) :
    Near (sectionAt (logbook f t2.m (j + 1)) σ)
      (Function.uncurry (reel.run j)) t x (d₂ c t2.m t) := by
  by_cases d : Diving (j + 1)
  · exact (h.dipped d).near ht σ c x hx
  · rw [dry d, ← dryRef (j := j) d]
    exact h.course.near (h.chart.calm d _ ht) σ x hx.1 c

/-! ### Seams -/

variable {x : Seat I}

omit [HarmCol] [ArcOK] in
lemma start (h : Session b f i 0) (σ) :
    EqOn (slice (sectionAt (logbook f i 0) σ) (t2.start i))
      (slice (part i 0).S (t2.start i)) workspace := by
  intro y hy
  have a : wake f i 0 (t2.start i, σ, y) = 0 :=
    (h.ready.slip_manifest h.stow).launch (x := (σ, y)) ⟨trivial, hy⟩
  change (part i 0).S (_, y + wake f i 0 (t2.start i, σ, y)) = _
  rw [a, add_zero]

omit [HarmCol] [ArcOK] in
lemma disk (h : Session b f i k) {t} (ht : t ∈ dates i k) (hx : x ∈ stage I) :
    x.2 + wake f i k (t, x) ∈ LaunchLabels.Address.disk :=
  work_disk ((h.spent ht).work h.chart.afloat.toPrices x.1 hx.2)

lemma depart (h : Session b f t2.m (j + 1)) (hx : x ∈ stage I) :
    logbook f t2.m (j + 1) (reel.cut j, x) =
      reel.anchor j (x.2 + wake f t2.m (j + 1) (reel.cut j, x)) := by
  by_cases d : Diving (j + 1)
  · exact (h.dipped d).start x hx
  · rw [dry d, ghost, reroute, dryRef (j := j) d]
    change reel.run j (reel.cut j) _ = _
    rw [Reel.run, seaStart h.sea.2]
    rfl

lemma finish (h : Session b f t2.m k) (hx : x ∈ stage I) :
    logbook f t2.m k (reel.cut k, x) =
      reel.anchor k (x.2 + wake f t2.m k (reel.cut k, x)) := by
  cases k with
  | zero =>
    exact tookOff (h.disk (stop_mem (Nat.zero_le _)) hx)
  | succ j =>
    by_cases d : Diving (j + 1)
    · exact (h.dipped d).stop x hx
    · rw [dry d, ghost, reroute, dryRef (j := j) d]
      exact Recorded.anchor_next h.sea.2 (h.disk (sea_right h.sea.2) hx)

omit [HarmCol] [ArcOK] in
lemma wake_seam (h : Session b f i (k + 1)) (hx : x ∈ stage I) :
    wake f i (k + 1) (reel.cut k, x) = wake f i k (reel.cut k, x) :=
  (h.ready.slip_manifest h.stow).launch hx

/-- We get equality even though we passed through a threaded chart,
thanks to the endpoint law. -/
lemma seam (h : Session b f i (k + 1)) (hx : x ∈ stage I) :
    logbook f i (k + 1) (reel.cut k, x) = logbook f i k (reel.cut k, x) := by
  obtain ⟨rfl, _⟩ := h.sea
  rw [h.depart hx, h.prev.finish hx, h.wake_seam hx]

omit [ArcOK] [Optics] [NearlyInternal.ColKernelTheory] in
lemma ref (h : Session b f i k) :
    Crossing (dates i k) (fun t => VJet.ceval ((part i k).c t))
      workspace (part i k).S := by
  have a := h.chart.afloat
  have c := a.pane.at' a.time.start
  exact {
    weather := Weather.cmd h.chart.reg
    dates := a.time.op.isOpen
    ord := a.time.ord
    room := work_open.isOpen
    reg := a.pane.reg.mono (prod_mono Subset.rfl work_disk)
    ode := fun ht hx => a.pane.ode ht (work_disk hx)
    start := ⟨_, a.time.start,
      c.inj.mono work_disk, fun hx => c.det (work_disk hx)⟩
  }

/-- Fluid carries injection and volume across each leg. -/
lemma crossing (h : Session b f i k) (σ) :
    Crossing (dates i k) (breezeOf f i k σ)
      workspace (sectionAt (logbook f i k) σ) := by
  induction k with
  | zero =>
    have a := h.chart.afloat.time.start
    exact ⟨h.floats.crosses h σ,
      _, a, (h.ref.bare a).congr (h.start σ).symm work_open.isOpen⟩
  | succ k ih =>
    obtain ⟨rfl, l⟩ := h.sea
    exact ⟨h.floats.crosses h σ, _, h.chart.afloat.time.start,
      ((ih h.prev).bare (stop_mem l.le)).congr
        (fun y hy => (h.seam (x := (σ, y)) ⟨trivial, hy⟩).symm) work_open.isOpen⟩

end Session

/-! ## Plotting through the same itinerary -/

/-- Launch data varying in a disc. -/
structure Testing (b : Banner I J) (f : 𝓡 → Impulse I) : Prop where
  seed {z} : ‖z‖ < 1 → Seed b (f z)
  disc (σ x) : Disc (fun z => f z σ x)

structure Tested (b : Banner I J) (f : 𝓡 → Impulse I) (i k : ℕ) : Prop where
  trial : Trial b (part i k) (fun z => order (f z) i k)
  wake : Sig.Plot (dates i k ×ˢ stage I) (fun z => wake (f z) i k)
  sparks : Sig.Plot (dates i k ×ˢ stage I) (fun z =>
    sparks (part i k) (order (f z) i k) (cash (f z) i k).w)

namespace Testing
variable {f : 𝓡 → Impulse I} (s : Testing b f)
include s

omit [HarmCol] [ArcOK] in
lemma step (h : Index i k)
    (m : Sig.Plot (stage I) (fun z => (cash (f z) i k).m))
    (w : Sig.Plot (stage I) (fun z => (cash (f z) i k).w)) :
    Tested b f i k :=
  have trial : Trial b (part i k) (fun z => order (f z) i k) :=
    ⟨fun hz => ((s.seed hz).attach h).ready,
     fun σ x _ => s.disc σ x, Disc.const _, m⟩
  have hw : Lubric (stage I) (Stowed b (part i k).Z (part i k).R)
      (fun z => (cash (f z) i k).w) := ⟨fun hz => ((s.seed hz).attach h).stow, w⟩
  ⟨trial, trial.slipping hw, trial.sparks_plot hw⟩

omit [HarmCol] [ArcOK] in
lemma tested (h : Index i k) : Tested b f i k := by
  induction k with
  | zero =>
    exact s.step h (fun _ _ => Disc.const _) (fun _ _ => Disc.const _)
  | succ k ih =>
    obtain ⟨rfl, l⟩ := h.sea
    have prev := ih h.prev
    exact s.step h
      (fun x hx => prev.trial.records (reel.cut k, x) ⟨stop_mem l.le, hx⟩)
      (fun x hx => prev.wake (reel.cut k, x) ⟨stop_mem l.le, hx⟩)

lemma plot (h : Index i k) :
    Sig.Plot (dates i k ×ˢ stage I) (fun z => logbook (f z) i k) := by
  have root := s.seed (z := 0) (by simp)
  have a := s.tested h
  rcases h.split with d | ⟨rfl, j, rfl, d⟩
  · simp only [dry d]
    exact Helm.reset_plot root.named h.chart.afloat
      (fun _ hz => ((s.seed hz).attach h).carried) a.wake
  · simp only [logbook, ite_eq_left d]
    exact Helm.plot (fun _ hz => ((s.seed hz).attach h).dive d)
      a.wake (Cabin.plot ((root.attach h).skiff d) a.trial)

end Testing

/-! ## Matching overlaps and gluing -/

open Topology

variable {t : 𝓡}

namespace Session

section
variable (h : Session b f i (k + 1))
include h

omit [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma cut : reel.cut k ∈ dates i k ∩ dates i (k + 1) := by
  obtain ⟨rfl, l⟩ := h.sea
  exact ⟨stop_mem l.le, h.chart.afloat.time.start⟩

omit [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma control (ht : t ∈ dates i k ∩ dates i (k + 1)) :
    (part i (k + 1)).c t = (part i k).c t :=
  (h.chart.cmd ht.2).symm.trans (h.prev.chart.cmd ht.1)

/-- Pure positions match on potential sources at the seam, since the
slipped positions and the slips themselves match. Thus they match
throughout the overlap. -/
lemma reset (ht : t ∈ dates i k ∩ dates i (k + 1)) :
    EqOn (slice (part i (k + 1)).S t) (slice (part i k).S t) sparkCore := by
  intro x hx
  refine coincide h.prev.ref h.ref (fun _ m => congrArg VJet.ceval (h.control m))
    h.cut (spark_work hx) ?_ ht
  obtain ⟨y, hy, rfl⟩ := (Helm.slip h.named h.chart.afloat.toPrices
    (h.spent h.cut.2) 0).2.surjOn hx
  have m : (0, y) ∈ stage I := ⟨trivial, spark_work hy⟩
  calc
    _ = logbook f i (k + 1) (reel.cut k, 0, y) := (h.source h.cut.2 0 y hy).symm
    _ = ghost f i k (reel.cut k, 0, y) :=
      (h.seam m).trans (h.prev.source h.cut.1 0 y hy)
    _ = _ := congrArg (fun u => (part i k).S (reel.cut k, y + u)) (h.wake_seam m).symm

/-- After matching **resetting** source positions the Eulerian velocity
matches on the overlap: apply the restart law to the momentum correction.
We may restart at looser depth (`h.cost`). -/
lemma current_match (σ) :
    EqOn (breezeOf f i (k + 1) σ) (breezeOf f i k σ) (dates i k ∩ dates i (k + 1)) := by
  have r : Restart (part i k) (part i (k + 1)) (order f i k) (order f i (k + 1))
      (dates i k ∩ dates i (k + 1)) 0 1 := {
    depth := h.cost
    width := by rw [h.sea.1, bridgeZ, bridgeZ]
    p := rfl
    a := (one_mul (1 : 𝓡)).symm
    ord := h.prev.ref.ord.inter h.ref.ord
    sub := inter_subset_right
    maps := fun _ ht => by simp only [one_mul, zero_add]; exact ht.1
    pure := fun _ ht => by rw [one_mul, zero_add]; exact h.reset ht
    matchAt := ⟨_, h.cut, by rw [one_mul, zero_add]; exact h.ready.push_manifest.launch⟩
  }
  intro _ ht
  funext x
  simpa only [one_mul, zero_add, one_smul, breezeOf] using
    (r.currents h.prev.ready h.ready ht (by simpa using (h.control ht).symm) σ x).symm

lemma meets {x} (hx : x ∈ stage I)
    (a : t ∈ dates i k) (b : t ∈ dates i (k + 1)) :
    logbook f i (k + 1) (t, x) = logbook f i k (t, x) :=
  coincide (h.prev.crossing x.1) (h.crossing x.1) (h.current_match x.1)
    h.cut hx.2 (h.seam hx) ⟨a, b⟩

end

lemma glue (h : Session b f i k) {j} (g : Session b f i j)
    {x} (hx : x ∈ stage I)
    (a : t ∈ dates i k) (b : t ∈ dates i j) :
    logbook f i k (t, x) = logbook f i j (t, x) := by
  rcases lt_trichotomy k j with lt | rfl | gt
  · obtain rfl := g.overlap lt a b
    exact (g.meets hx a b).symm
  · rfl
  · obtain rfl := h.overlap gt b a
    exact h.meets hx b a

end Session

def joined (f : Impulse I) (i : ℕ) : Scroll I :=
  fun q => logbook f i (pick i q.1) q

def track (f : Impulse I) (i : ℕ) : Yaw I → Path :=
  sectionAt (joined f i)

namespace Session

variable (h : Session b f i k)
include h

lemma ag : EqOn (joined f i) (logbook f i k) (dates i k ×ˢ stage I) := by
  rintro ⟨t, x⟩ m
  obtain ⟨e, a, _⟩ := picked h.row (h.chart.dates m.1)
  exact ((h.toSeed.attach e).glue h m.2 a m.1)

lemma agree (σ) :
    EqOn (track f i σ) (sectionAt (logbook f i k) σ) (aboard (part i k)) :=
  fun q m => h.ag (x := (q.1, σ, q.2)) ⟨m.1, trivial, m.2⟩

lemma germ {x} (ht : t ∈ dates i k) (hx : x ∈ workspace) (σ) :
    track f i σ =ᶠ[𝓝 (t, x)] sectionAt (logbook f i k) σ :=
  (h.agree σ).eventuallyEq_of_mem
    (((h.crossing σ).dates.prod work_open.isOpen).mem_nhds ⟨ht, hx⟩)

lemma lands (σ) :
    Arrival b (part i k) (order f i k) (cash f i k).w σ (track f i σ) := by
  have c := h.crossing σ
  refine ⟨h.ready, rfl, h.stow,
    (c.move h.chart.afloat.time.op work_open).congr (h.agree σ), ?_, ?_⟩
  · intro x hx t ht
    exact deriv_match c.dates ht (c.ode ht hx) (fun _ m => h.agree σ ⟨m, hx⟩)
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (h.agree σ (x := (t, x)) ⟨ht, spark_work hx⟩).trans (h.source ht σ x hx)

end Session

/-! ## Paying out -/

abbrev Acts (i : ℕ) := ↥(Iic (last i))

omit [Material.Farm] [ReferenceMotion.Plate] [GridOK] [Depth₂] [Routes] [Almanac] [Ready₂]
  [FarApart] [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma unionDates (hi : i ≤ t2.m) : piece i ⊆ ⋃ k : Acts i, dates i k.val := by
  intro t ht
  obtain ⟨h, a, _⟩ := picked hi ht
  exact mem_iUnion.mpr ⟨⟨_, h.col⟩, a⟩

namespace Seed

variable (s : Seed b f) (hi : i ≤ t2.m)
include s hi

omit [Recorded] [GridOK] [Depth₂] [Routes] [Almanac] [Ready₂] [FarApart] [ArcOK] [Optics]
  [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [NearlyInternal.ColKernelTheory] [HarmCol] [LaunchDepth.Cabinet] in
lemma session (k : Acts i) : Session b f i k.val :=
  s.attach ⟨hi, k.property⟩

lemma track_reg :
    RegularOn (Function.uncurry (track f i)) (univ ×ˢ piece i ×ˢ workspace) := by
  have g : RegularOn (joined f i) ((⋃ k : Acts i, dates i k.val) ×ˢ stage I) := by
    rw [iUnion_prod_const]
    exact regularOn_iUnion
      (fun k => (s.session hi k).chart.afloat.time.op.prod (.prod .univ work_open))
      (fun k => (s.session hi k).floats.reg.congr (s.session hi k).ag)
  exact g.comp (RegularOn.id.snd.fst.prod (RegularOn.id.fst.prod RegularOn.id.snd.snd))
    (fun _ m => ⟨unionDates hi m.2.1, m.1, m.2.2⟩)

lemma euler (σ) :
    MovingDomain.Euler (piece i ×ˢ workspace) (piece i ×ˢ sparkCore)
      (track f i σ) (SupplementaryPaths.recv (breeze i) (track f i σ)) 0 := by
  refine SupplementaryPaths.euler_glue work_open (Almanac.region hi) _ (unionDates hi) ?_
  intro k
  have h := s.session hi k
  refine SupplementaryPaths.euler_on (h.lands σ).euler work_open Subset.rfl h.chart.afloat.time.op
    (fun _ _ => rfl) (fun _ m => ?_) (fun _ _ => rfl)
  rw [SupplementaryPaths.recv, SupplementaryPaths.recv, breeze, h.chart.cmd m.1]

lemma run (σ) :
    SupplementaryPaths.LaunchedMotion (piece i) workspace sparkCore (t2.start i) (gate₂ i) (f σ)
      (track f i σ) (breeze i) 0 :=
  have h := s.attach (first hi)
  have start : EqOn (slice (track f i σ) (t2.start i))
      (slice (part i 0).S (t2.start i)) workspace :=
    fun x hx => (h.agree σ (x := (_, x)) ⟨h.chart.afloat.time.start, hx⟩).trans (h.start σ hx)
  {
    time := Almanac.region hi
    start := Almanac.start hi
    op := work_open
    inset := spark_inset
    euler := s.euler hi σ
    size := by
      rintro ⟨t, x⟩ m
      obtain ⟨e, a, _⟩ := picked hi m.1
      exact (s.attach e).floats.size (t, σ, x) ⟨a, trivial, m.2⟩
    anchor := start.trans ((park hi).mono work_disk)
    launch := (h.lands σ).launch rfl start
  }

lemma anchor (σ) (ht : t ∈ piece i) : Anchor workspace i (track f i σ) t where
  early e x hx :=
    have h := s.attach (first hi)
    have a := from_early hi ht e
    (h.nearHarbor a σ x hx).congr (h.germ a hx σ) (.refl ..)
  neck := by
    rintro j c rfl hj a x hx
    have h := s.attach (seaIndex hj)
    exact (h.nearSea a σ c x hx).congr (h.germ a hx.1 σ) (.refl ..)

lemma earns (ht : t ∈ piece i) : Earned b i t (track f i) := by
  obtain ⟨e, a, d⟩ := picked hi ht
  have h := s.attach e
  have fee := h.earned a d
  refine ⟨?_, ⟨fee.tack.pos, fee.tack.rigged⟩⟩
  intro σ τ
  have w := fee.wear σ τ
  exact {
    active := fun hx => (w.active hx).congr (h.germ a hx.1 σ)
    shift := fun hx => (w.shift hx).congr (h.germ a hx.1 σ)
      (fun _ hy => h.germ a hy.1 τ)
    flat := fun dry x hx => (w.flat dry x hx).congr (h.germ a hx σ)
    warp := fun hx => (w.warp hx).congr (h.germ a hx σ)
  }

end Seed

open Return (fee)

omit [LaunchLabels.Address] [LaunchDepth.Cabinet] [Interlude] [Material.Farm]
  [ReferenceMotion.Plate] [Recorded] [GridOK] [Depth₂] [Routes] [Almanac]
  [Ready₂] [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma coldY {Y : Path} {x d} (h : Paired Y t x d (secZ i)) :
    JetBound (closedBall 0 (Return.fee 300)⁻¹) (fun s => Y (s, x)) t 1 := by
  obtain ⟨_, _, _, _, _, r⟩ := h
  have p : 0 ≤ secZ i := by
    unfold secZ
    split
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · exact (Real.exp_pos _).le
  have z : (0 : AsymptoticVector3) ∈ window paidX⁻¹ (secZ i)⁻¹ :=
    ⟨((norm_hor_le _).trans_eq norm_zero).trans (by tfast),
     (norm_zero.trans_le (inv_nonneg.mpr p))⟩
  exact r.jet.left (fun _ m => ⟨(mem_closedBall_zero_iff.mp m).trans (by tfast), z⟩)

lemma Seed.stamp (s : Seed b f) (hi : i ≤ t2.m) (σ) :
    Stamped i (f σ) (track f i σ) := by
  have stable {t u x} (m : (t, x) ∈ piece i ×ˢ workspace)
      (d : ‖u - t‖ ≤ (Return.fee 300)⁻¹) : (u, x) ∈ piece i ×ˢ workspace :=
    ⟨Almanac.near hi m.1 (d.trans_lt (by tfast)), m.2⟩
  refine {
    run := s.run hi σ
    anchor := s.anchor hi σ
    coldY := ⟨stable, fun m => coldY (((s.earns hi m.1).wear σ σ).warp m.2)⟩
    coldCurl := ⟨stable, ?_⟩
  }
  rintro t x ⟨ht, hx⟩
  obtain ⟨e, a, _⟩ := picked hi ht
  have h := s.attach e
  have r := (h.ready.spark_jet h.stow (σ, x) ⟨trivial, hx⟩).jet a
  have fee := (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    e.chart.afloat.deep : rate 493 / _ ≤ _).trans (by tfast : _ ≤ cold)
  refine ((r.mono fee).mono_set (closedBall_subset_closedBall (by tfast))).congr ?_
  filter_upwards [e.chart.afloat.time.op.isOpen.mem_nhds a] with u hu
  exact (h.lands σ).spark (x := (u, x)) ⟨hu, hx⟩

def wakeOut (f : Impulse I) :=
  Function.curry (slice (wake f t2.m reel.m) (reel.cut reel.m))

omit [LaunchLabels.Address] [LaunchDepth.Cabinet] [Material.Farm]
  [ReferenceMotion.Plate] [Recorded] [GridOK] [Depth₂] [Routes] [Almanac] [Ready₂]
  [FarApart] [ArcOK] [Optics] [YardLaws] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma finalIndex : Index t2.m reel.m :=
  ⟨le_rfl, by rw [last, ite_eq_left rfl]⟩

lemma Seed.exit (s : Seed b f) : Exit b workspace (track f t2.m) (wakeOut f) := by
  have h := s.attach finalIndex
  have t := stop_mem le_rfl
  have a := h.chart.afloat
  have w := h.spent t
  have price := a.toPrices
  rw [bridgeZ] at w price
  have pos : 0 < R₁ 0 := GridOK.top₁.trans_gt (Real.exp_pos _)
  have q : R₁ 0 ≤ (part t2.m reel.m).R := GridOK.top₁.trans_le price.deep
  refine {
    run := ?_
    good := w.good
    size := fun σ x hx =>
      (price.reach_norm (w.bound (σ, x) ⟨trivial, hx⟩)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le pos q)
    vert := fun σ x hx => ((w.mono pos q).bound (σ, x) ⟨trivial, hx⟩).2
    slope := h.slope t
  }
  intro σ x hx
  have g : (σ, x) ∈ stage I := ⟨trivial, hx⟩
  rw [← Recorded.timing.last]
  exact (h.agree σ (x := (_, x)) ⟨t, hx⟩).trans ((h.finish g).trans (anchored (h.disk t g)))

def reply (f : Impulse I) : Reply I := ⟨track f, wakeOut f⟩

lemma Testing.family {g} (s : Testing b g) : Family (reply ∘ g) where
  trail {i} hi σ := {
    y := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨e, a, _⟩ := picked hi ht
      exact s.plot e (t, σ, x) ⟨a, trivial, hx⟩
    curl := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨e, a, _⟩ := picked hi ht
      exact ((s.tested e).sparks (t, σ, x) ⟨a, trivial, hx⟩).congr
        (fun _ hz => ((((s.seed hz).attach e).lands σ).spark (x := (t, x)) ⟨a, hx⟩).symm)
  }
  exit σ x hx :=
    (s.tested finalIndex).wake (_, σ, x) ⟨stop_mem le_rfl, trivial, hx⟩

lemma service (h : Named b) : Service b reply where
  serves {f} a :=
    have s : Seed b f := ⟨h, a⟩
    {
      stamp := s.stamp
      wear := fun hi σ τ _ ht => (s.earns hi ht).wear σ τ
      reg := s.track_reg
      tack := fun hi _ ht => (s.earns hi ht).tack
      exit := s.exit
    }
  plot a d := Testing.family (b := b) ⟨fun hz => ⟨h, a _ hz⟩, d⟩

theorem solved : EarlySolver where
  service a b := ⟨_, service ⟨a, b⟩⟩

end PressureFeedback.Sloop

end

/-! # Short solver, conclusion -/

public section

namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement
open VorticityClearance

theorem earlySolver [NearlyInternal.ColKernelTheory]
    [HarmCol] :
    WStep (HarmonicTransfer.FarApart ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK
      YardLaws GridOK Routes Recorded Almanac Ready₂ ArcOK Depth₂ Optics)
      (: EarlySolver) := by
  filter_upwards
  intros
  exact solved

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
