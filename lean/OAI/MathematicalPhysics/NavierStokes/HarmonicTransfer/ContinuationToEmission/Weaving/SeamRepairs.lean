module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CoupledFeedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Flight
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.Border
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Seam repairs from Pre

Following Paper II §A16. For each call (external parameters)
and trial release source (the fixed point variable):

* Take the grating coming out of that release; record its estimates
  and readout; hence run the Pre solver with the grating injected.
* To continue through emission we want to repair the release trial.
  We cut off certain Pre fields (see `Border` for rates),
  after subtracting the nominal baseline. For the density that
  subtraction includes the injected grating. Across the seam,
  before adding the repair the release is exactly at baseline;
  after adding the repair it agrees with Pre.
* Also cut to prepare the thread initial fields.
* To facilitate later recovery of moments by playing, provide
  cutoff versions of Pre's moments `N,J,G`, in the wide macro class.

The output certificate is `Trial`. Further stages, including stress,
are in `Assemble`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ContinuationToEmission.Weaving

open Analysis.AsymptoticField ThroughLayer Packet
open FocusingFixedPoint (win chart memBox nominal Lanelet Sea roof hush)
open scoped FastPack
open Border (Cut Marked sheet sheet_fits lane lane_fits)

variable [Scale]

/-! ## Corrections -/

/-- The lane cut returns a physical field. -/
def strip (p : Lanelet) : PhysQ := playQ (lane.clip p)

section

variable [Capacity] [Prelude] [Vacuum] [FocusingFixedPoint.Nominal] [FocusingFixedPoint.Solver]

abbrev profileData (n : Note) := (Prelude.wind n).new

def wall (v : WallVar) (n : Note) := (profileData n).wall 0 v

def field (j : LayerVar) (b : Block) (i : Strip) (n : Note) := (profileData n).field j b i

def dp (n : Note) := wall .inner n - nominal.ip

variable (b : Block) (i : Strip)

def du (n : Note) := field .u b i n - nominal.u b i
def dm (n : Note) := field .m b i n - (Prelude.wind n).ground b i
def da (n : Note) := field .wa b i n - 1

/-- Cut off departures from the baseline: displacement potential,
inner pressure, motion/density (subtract grating as well). -/
public def repair (n : Note) : VacuumFeedback.Repair :=
  (sheet.clip (wall .X n), sheet.clip (dp n), fun b i =>
    ((strip (du b i n), strip (field .v b i n)), 0, strip (dm b i n)))

/-- Initial data, extended across the emitting slab. -/
public def seed (n : Note) (b : Block) (i : Strip) : FiberEquations.Thread PhysQ :=
  ((strip (field .wx b i n), 1 + strip (da b i n)), 0, strip (field .k b i n))

end

/-! ## What we need to start the trial -/

@[expose] public section

/-- A version on the emitting slab, enough to recover moments
on the seam. -/
def OnSeam (p : ExteriorPotential.Sheet Segment.pre.tile) : Prop :=
  ∃ q : Skt, Packet.Sync seamTimes p q ∧ Packet.TSlow .wide q

structure SeamMoments (p : State Segment.pre.tile) : Prop where
  N : OnSeam p.wall.N
  J : OnSeam p.wall.J
  G : OnSeam p.wall.G

variable [Params] [Capacity] [Challenge] [Release]

/-- Both inputs (external data, feedback unknown). -/
abbrev Shuttle := Call × Source

abbrev sourceSet : Set Source := {x | x.Good}

def shuttleSet : Set Shuttle := callSet ×ˢ sourceSet

/-- Candidate grating, from a trial source. -/
abbrev reed (x : Source) := (x.s .wet).gr

abbrev Shuttle.note (z : Shuttle) : Note := (z.1, reed z.2)

structure SeedQuality (b : Block) (i : Strip) (t : FiberEquations.Thread PhysQ) : Prop where
  wx : TrackFit .wide (track b i) t.wx (Real.exp (-1e37))
  wa : TrackFit .wide (track b i) (t.wa - 1) (Real.exp (-1e37))
  wq : t.wq = 0

variable [Prelude] [Vacuum] [FocusingFixedPoint.Nominal] [FocusingFixedPoint.Solver]

abbrev early (z : Shuttle) := Prelude.state z.note
abbrev bottom (z : Shuttle) := Prelude.base z.note
abbrev top (z : Shuttle) := Prelude.ebase z.note
abbrev hem (z : Shuttle) := repair z.note

variable [AxisymmetricTransport] [Spool] [Birth] [Layout]
  [LayoutBounds] [Meters] [Shade] [ElasticDrive.Demand]

abbrev action (z : Shuttle) := VacuumFeedback.motion z.2 (hem z)

/-- Certificate for starting the repair. The links `X`, `pressure`,
`motion`, `thread` are exact identities on the seam, in the respective
packet/played representations. They will yield a trial that matches
in all variables — crucial for the silence condition in source update. -/
structure Trial (z : Shuttle) : Prop where
  note : z.note ∈ noteSet
  source : z.2.Good
  near : TouchesNarrow (reed z.2)
  reads : Rectification.Reads (ExteriorPotential.cvt .inner (z.2.s .wet).engine.iY (z.2.s .wet).iF)
    (ElasticDrive.Demand.target + z.2.jet .wet)
  supplies : Supplies z.note
  along : Along (early z) (bottom z) .pre (early z) (bottom z)
  before : (early z).Before
  pre_exact : (early z).Exact (bottom z) FocusingFixedPoint.joinᶜ
  moments : SeamMoments (early z)
  good : (hem z).Good
  quality (b i) : SeedQuality b i (seed z.note b i)
  X : Packet.Sync seamTimes (early z).wall.X (VacuumFeedback.X z.2 (hem z))
  pressure : Packet.Sync seamTimes (early z).wall.iPress (VacuumFeedback.iPress z.2 (hem z))
  motion (b i) : MotionSync seamTimes ((early z).motion b i) (action z b i)
  thread (b i) : ThreadSync seamTimes ((early z).thread b i) (seed z.note b i)

end

/-! ## Transfer of inputs to the cuts -/

section

variable [Capacity] [Params] {n : Note} {m m' : ℝ}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {a b : Tile X} {p q : Note → Packet a}

/-- Reality and dependence (without an estimate). We'll reuse them
when improving the estimate for a deviation from a nominal value. -/
structure Fabric (p : Note → Packet a) : Prop where
  rig : RigOn p noteSet
  real : ∀ n ∈ noteSet, star (p n) = p n

theorem Fabric.const {p : Packet a} (hr : star p = p) : Fabric (fun _ => p) :=
  ⟨.const _, fun _ _ => hr⟩

theorem Fabric.sub (hp : Fabric p) (hq : Fabric q) : Fabric (fun n => p n - q n) :=
  ⟨hp.rig.sub hq.rig, fun n hn => by rw [star_sub, hp.real n hn, hq.real n hn]⟩

/-- Input to a cut: bundle the Pre estimate and dependence. -/
structure Piece (k : X → Key X) (p : Note → Packet a) (m : ℝ) : Prop extends Fabric p where
  pays : ∀ n ∈ noteSet, ∀ x ∈ a.dom, Pays (k x) (p n) m

variable {k : X → Key X}

theorem Piece.marked (h : Piece k p m) (hn : n ∈ noteSet) : Marked k (p n) m :=
  ⟨h.real _ hn, h.pays _ hn⟩

theorem Piece.mono (h : Piece k p m) (le : m ≤ m') : Piece k p m' :=
  ⟨h.toFabric, fun _ hn _ hx => (h.pays _ hn _ hx).mono le⟩

theorem Piece.clip [Frame X] {c : Cut a b} (h : Piece k p m) (fit : c.Fits k) :
    RigOn (fun n => c.clip (p n)) noteSet :=
  fun _ d hd => fit.disc (h.rig d hd) (fun z hz => h.marked (hd z hz))

end

namespace Piece

section

variable {p : Note → Sea} (h : Piece chart.box p m)
include h

theorem sync (hn : n ∈ noteSet) : Sync seamTimes (p n) (sheet.clip (p n)) :=
  sheet_fits.sync (h.marked hn)

theorem pale (hn : n ∈ noteSet) : Pale .wide (sheet.clip (p n)) m :=
  (sheet_fits.marked (h.marked hn)).sheet

theorem shadow (hn : n ∈ noteSet) : OnSeam (p n) :=
  ⟨_, h.sync hn, (h.pale hn).macro.t⟩

end

section
variable [Layout] [LayoutBounds]
  {b i} {p : Note → Lanelet} (h : Piece (memBox b i) p m)
include h

theorem stripRig : RigOn (fun n => strip (p n)) noteSet :=
  (h.clip (lane_fits _)).cmap playQ

theorem stripSync (hn : n ∈ noteSet) : TrigonometricField.Sync seamTimes
    (FocusingFixedPoint.play (p n)) (strip (p n)) :=
  ((lane_fits _).sync (h.marked hn)).playQ

theorem fit (hn : n ∈ noteSet) :
    TrackFit .wide (track b i) (strip (p n)) m :=
  ((lane_fits _).marked (h.marked hn)).track

end

end Piece

end

/-! ### Restoring baseline terms -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {a b : Tile X} {p : TrigonometricField a} {r s : TrigonometricField b}

public theorem hush_sub (h : TrigonometricField.Sync seamTimes p r)
    (he : TrigonometricField.Silent (s - r)) :
    TrigonometricField.Sync seamTimes p s :=
  h.right (fun _ _ hx e => (sub_eq_zero.mp (he _ hx e)).symm)

theorem quiet (h : TrigonometricField.Sync seamTimes p r) (qs : TrigonometricField.Silent s) :
    TrigonometricField.Sync seamTimes p (s + r) :=
  hush_sub h (by simpa)

end

theorem packetQuiet {p : Sea} {r s : Skt} (h : Sync seamTimes p r) (qs : Silent s) :
    Sync seamTimes p (s + r) :=
  fun j => quiet (h j) (qs j)

theorem restorePressure {p q : Sea} {r s d : Skt} (h : Sync seamTimes (p - q) r)
    (base : Sync seamTimes q d) (qs : Silent s) : Sync seamTimes p (d + s + r) := by
  simpa only [add_sub_cancel, ← add_assoc] using base.add (packetQuiet h qs)

theorem restore {p q : Lanelet} {r s : PhysQ} {d : Qpkt}
    (h : TrigonometricField.Sync seamTimes (FocusingFixedPoint.play (p - q)) r)
    (base : Sync seamTimes q d) (qs : TrigonometricField.Silent (s - d.playQ)) :
    TrigonometricField.Sync seamTimes (FocusingFixedPoint.play p) (s + r) := by
  have hp : TrigonometricField.Sync seamTimes (FocusingFixedPoint.play q) s := hush_sub base.playQ qs
  simpa only [map_sub, add_sub_cancel] using hp.add h

theorem restoreOne {p : Lanelet} {r : PhysQ}
    (h : TrigonometricField.Sync seamTimes (FocusingFixedPoint.play (p - 1)) r) :
      TrigonometricField.Sync seamTimes (FocusingFixedPoint.play p) (1 + r) := by
  rw [map_sub, show FocusingFixedPoint.play 1 = 1 from FocusingFixedPoint.stageDeck.play_one] at h
  simpa only [add_sub_cancel] using TrigonometricField.Sync.one.add h

theorem playZero : TrigonometricField.Sync seamTimes (FocusingFixedPoint.play 0) (0 : PhysQ) :=
  FocusingFixedPoint.play.map_zero.symm ▸ TrigonometricField.Sync.zero

/-! ### Preparing all the pieces -/

theorem repair_tiny : hush ≤ VacuumFeedback.Repair.radius := by tfast
theorem seed_tiny : hush ≤ Real.exp (-1e37) := by tfast

theorem time_tiny {x} (hx : x ∈ win.slab.qSlab.dom) : hush / ‖x.1.1.1‖ ≤ hush :=
  div_le_self (Real.exp_pos _).le
    ((by tfast : 1 ≤ ‖emissionTimescale‖).trans (FocusingFixedPoint.norm_time_ge hx.1.1.1))

section

wvariable FocusingFixedPoint.IsFocusingSolution PreludeOK

variable {n : Note}

theorem ready (hn : n ∈ noteSet) : (profileData n).Mark (Prelude.wind n).ground :=
  FocusingFixedPoint.IsFocusingSolution.new (PreludeOK.supplies n hn).good

theorem plays {f : 𝓡 → Note} (df : Disc f) (hf : ∀ z, ‖z‖ < 1 → f z ∈ noteSet) :
    FocusingFixedPoint.ProfileData.Plays (fun z => profileData (f z)) :=
  FocusingFixedPoint.IsFocusingSolution.plays_new
    (PreludeOK.wind df hf) fun z hz => (PreludeOK.supplies _ (hf z hz)).good

public theorem rig_state : RigOn Prelude.state noteSet :=
  fun _ d hd => (plays d hd).state _ ((Disc.const FocusingFixedPoint.cut).mul (PreludeOK.defect d hd))

theorem wall_roof (j) : Piece chart.box (wall j) roof where
  real _ hn := congrFun (ready hn).wall j
  rig _ d hd := ((plays d hd).wall _ (.const 0)).apply j
  pays _ hn _ hx := ((ready hn).surface hx).wall j

theorem wallX : Piece chart.box (wall .X) hush :=
  ⟨(wall_roof _).toFabric, fun _ hn _ hx => ((ready hn).surface hx).X⟩

theorem field_roof (j b i) : Piece (memBox b i) (field j b i) roof where
  real _ hn := congrFun (congrFun ((ready hn).field j) b) i
  rig _ d hd := (((plays d hd).field j).apply b).apply i
  pays _ hn _ hx := ((ready hn).interior b i hx).field j

theorem spin (b i) : Piece (memBox b i) (field .v b i) hush :=
  ⟨(field_roof ..).toFabric, fun _ hn _ hx =>
    ((ready hn).interior b i hx).v.mono (time_tiny hx)⟩

theorem wx (b i) : Piece (memBox b i) (field .wx b i) hush :=
  ⟨(field_roof ..).toFabric, fun _ hn _ hx => ((ready hn).interior b i hx).wx⟩

theorem wa (b i) : Piece (memBox b i) (da b i) hush :=
  ⟨(field_roof ..).toFabric.sub (.const (star_one _)),
    fun _ hn _ hx => ((ready hn).interior b i hx).wa⟩

theorem moments (hn : n ∈ noteSet) : SeamMoments (Prelude.state n) :=
  ⟨(wall_roof .N).shadow hn, (wall_roof .J).shadow hn, (wall_roof .G).shadow hn⟩

/-! ### The seed -/

public theorem rig_seed (b i) : RigOn (fun n => seed n b i) noteSet :=
  ((wx b i).stripRig.prodMk ((RigOn.const _).add (wa b i).stripRig)).prodMk
    ((RigOn.const _).prodMk (field_roof .k b i).stripRig)

theorem thread (hn : n ∈ noteSet) (b i) :
    ThreadSync seamTimes ((Prelude.state n).thread b i) (seed n b i) where
  wx := (wx b i).stripSync hn
  wa := restoreOne ((wa b i).stripSync hn)
  wq := playZero
  k := (field_roof .k b i).stripSync hn

theorem quality (hn : n ∈ noteSet) (b i) : SeedQuality b i (seed n b i) where
  wx := ((wx b i).mono seed_tiny).fit hn
  wa := by
    change TrackFit .wide (track b i) (1 + strip (da b i n) - 1) _
    rw [add_sub_cancel_left]
    exact ((wa b i).mono seed_tiny).fit hn
  wq := rfl

/-! ### The repair -/

wvariable FocusingFixedPoint.NominalLaw

theorem ip : Piece chart.box dp hush :=
  ⟨(wall_roof _).toFabric.sub (.const FocusingFixedPoint.NominalLaw.law.single_ip.real),
    fun _ hn _ hx => ((ready hn).surface hx).ip⟩

theorem axial_u (b i) : Piece (memBox b i) (du b i) hush :=
  ⟨(field_roof ..).toFabric.sub (.const (FocusingFixedPoint.NominalLaw.law.single_u b i).real),
    fun _ hn _ hx => ((ready hn).interior b i hx).du.mono (time_tiny hx)⟩

theorem mass (b i) : Piece (memBox b i) (dm b i) hush := by
  have g : Fabric (fun n => nominal.m b i + (Prelude.wind n).boost b i) :=
    ⟨(RigOn.const _).add ((PreludeOK.wind.snd.snd.fst.apply b).apply i),
      fun n hn => by
        rw [star_add, (FocusingFixedPoint.NominalLaw.law.single_m b i).real]
        exact congrArg (_ + ·) (congrFun (congrFun (PreludeOK.supplies n hn).good.real_boost b) i)⟩
  exact ⟨(field_roof ..).toFabric.sub g, fun _ hn _ hx => ((ready hn).interior b i hx).dm⟩

public theorem rig_repair : RigOn repair noteSet :=
  (wallX.clip sheet_fits).prodMk <|
    (ip.clip sheet_fits).prodMk (RigOn.pi fun b => RigOn.pi fun i =>
      ((axial_u b i).stripRig.prodMk (spin b i).stripRig).prodMk
        ((RigOn.const _).prodMk (mass b i).stripRig))

theorem good (hn : n ∈ noteSet) : (repair n).Good where
  X := (wallX.mono repair_tiny).pale hn
  ip := (ip.mono repair_tiny).pale hn
  u b i := ((axial_u b i).mono repair_tiny).fit hn
  v b i := ((spin b i).mono repair_tiny).fit hn
  w _ _ := rfl
  m b i := ((mass b i).mono repair_tiny).fit hn

end

/-! ## Providing the Trial -/

section
wvariable Release.Law

omit [Params] in
public theorem rig_reed : RigOn reed sourceSet :=
  (Source.rig_scene.apply _).fst.fst.snd.snd

wvariable WideOnly ElasticDrive.Flight ElasticDrive.FullBounds ElasticDrive.ReadFlight

omit [Params] in
/-- Read off the release grating, also near the dry one. -/
theorem release {x : Source} (hx : x.Good) :
    Attested .wide (reed x) ∧ TouchesNarrow (reed x) ∧
      Rectification.Reads (ExteriorPotential.cvt .inner (x.s .wet).engine.iY (x.s .wet).iF)
        (ElasticDrive.Demand.target + x.jet .wet) := by
  obtain ⟨q, hq, he, hj⟩ := hx.result.request
  have full : ElasticDrive.Full (fun w => (x.s w).engine) := ⟨q, hq, he.symm⟩
  let f (w : World) := (x.s w).gr
  have attested w : Attested w.width (f w) :=
    let h := ElasticDrive.Flight.tuned full w
    ⟨h.input.gr, h.programmed, h.input.gr_real⟩
  rw [← World.wet_wide]
  refine ⟨attested .wet, ⟨_, attested .dry, ?_⟩, ?_⟩
  · have h : ‖duoDiff f‖ ≤ 1 := (ElasticDrive.FullBounds.bounds full).gr.fits.bound.diff.norm_const
    change ‖f .wet - f .dry‖ ≤ _
    rw [← smul_duoDiff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (by tfast)
  · change Rectification.StateReads (x.scene .wet).engine _
    rw [← congrFun he World.wet, ← hj]
    exact ElasticDrive.ReadFlight.read hq World.wet

wvariable Spool.Law SceneLaw FocusingFixedPoint.IsFocusingSolution PreludeOK
  FocusingFixedPoint.NominalLaw FocusingFixedPoint.NominalSync

public theorem trial {z} (hz : z ∈ shuttleSet) : Trial z := by
  -- Run Pre using this trial grating.
  have hx : z.2.Good := hz.2
  obtain ⟨gr, near, reads⟩ := release hx
  have hn : z.note ∈ noteSet := ⟨hz.1, gr⟩
  have s := PreludeOK.supplies _ hn
  have merits := ready hn
  have eqs := FocusingFixedPoint.IsFocusingSolution.transfer s.good (Prelude.defect z.note)
  have along : Along (early z) (bottom z) .pre (early z) (bottom z) :=
    ⟨eqs.conforms s.gap, fun h => h, merits.layer _, merits.rate _, fun h => h⟩

  -- Package the results; check the exact match at the seam.
  have sub : seamTimes ⊆ Set.univ := Set.subset_univ _
  have base := FocusingFixedPoint.NominalSync.sync
  have bound := SceneLaw.bounds hx.result.test
  refine ⟨hn, hx, near, reads, s, along, merits.before _, eqs.exact_new, moments hn,
    good hn, quality hn, packetQuiet (wallX.sync hn) (bound.Xw.good .wet).silent,
    restorePressure (ip.sync hn) (base.ip.mono sub) (bound.bore.good .wet).silent,
    ?_, thread hn⟩
  intro b i
  have match_m : Sync seamTimes ((Prelude.wind z.note).ground b i)
      (AxisymmetricTransport.m b i + (z.2.s .wet).inject b i) :=
    ((base.m b i).mono sub).add (s.injection b i)
  have weld := hx.weld .wet b i
  exact ⟨restore ((axial_u b i).stripSync hn) ((base.u b i).mono sub) weld.sil_u,
    quiet ((spin b i).stripSync hn) weld.sil_v, quiet playZero weld.sil_w,
    restore ((mass b i).stripSync hn) match_m weld.sil_m⟩

end

end HarmonicTransfer.ContinuationToEmission.Weaving

end

end OAI.MathematicalPhysics.NavierStokes
