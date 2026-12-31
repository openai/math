module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.Chamber
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.StripEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence

/-!
# Certification at a single stress

We issue an archive stamp at any actual charging performance:

* authenticate, reading the phase-sampled solution from packets
  (the Euler laws already hold by `Exact`);
* draw site regularity and seam agreements from the scroll calculus;
* collect flow bounds.

The last step includes stability of the charted flow even in the
early part of charging. Its clear-stretch input from the base momentum
solver suffices since the actual flow there reads back at the plain
level (no lift/fast label remains in the clear corridor). The other
input to stability is noncollapse; we show this directly by the floor
and positivity after sampling.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open Analysis.AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast

variable [Scale]

open ChamberSolution (sites nodes Node Site)
open Filter
open scoped Topology Matrix

/-! ## Picture reader

`ChamberSolution` lets us present witnesses to the Euler laws in any suitable
field algebra. Here that algebra consists of packets. Reading it at an
angle means a sector evaluation with that angle; for the fields of our
`Patch` the result is actually real and independent of angle. -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {b : Tile X}

def frequency (a : 𝓡) : Label →+ 𝓡 where
  toFun i := Label.m i * a
  map_add' := by simp [add_mul]
  map_zero' := by simp

theorem band_ev (g : Packet b) (x a) :
    Pack.sector (frequency a) (Packet.ev x g) = Packet.eval x a g :=
  (Pack.hasSum_sector ..).unique (Packet.hasSum_eval ..)

abbrev bd (f : Packet b) (x : X) (a : 𝓡) := Packet.pd x f + (a : 𝓒) • Packet.da f

lemma bd_pd (f : Packet b) (d) : bd f d 0 = Packet.pd d f := by simp [bd]
lemma bd_da (f : Packet b) : bd f 0 1 = Packet.da f := by simp [bd, Packet.pd_zero_dir]

theorem band_cd (g : Packet b) {x : X × 𝓡} (hx : x.1 ∈ b.dom) (d) :
    HasRegularDerivAlongAt x d (fun y => Pack.sector (frequency y.2) (Packet.ev y.1 g))
      (Pack.sector (frequency x.2) (Packet.ev x.1 (bd g d.1 d.2))) := by
  simp only [band_ev]
  exact Packet.diff_eval g hx d

end

variable [Params] [FarApart]

def target (s : Site) : PlainPt := ((s.node.1, s.y), s.q)

def reader : ChamberSolution.Reader page where
  point := Prod.fst
  read n := Pack.sector (frequency n.a)

lemma value_zero (b i s) : value b i s 0 = 0 := by simp [value]

lemma value_one (b i s) : value b i s 1 = 1 := by simp [value]

lemma home {s} (hs : s ∈ sites hours.dom) : target s ∈ plain.dom :=
  ⟨⟨⟨hs.1, trivial⟩, hs.2.1⟩, hs.2.2⟩

namespace Reader

theorem mem {n} (hn : n ∈ nodes hours.dom) : reader.point n ∈ page.dom :=
  to_ear ⟨hn, trivial⟩

theorem base_cd (f : Leaf) {n} (hn : n ∈ nodes hours.dom) (d : Node) :
    HasRegularDerivAlongAt n d (fun z => reader.base z f)
      (reader.base n (bd f d.1 d.a)) :=
  band_cd f (mem hn) d

lemma layer (b i s f) :
    reader.layer b i s f = Pack.sector (frequency s.a) (Packet.ev (target s) (f b i)) := rfl

theorem layer_cd (b i) (f : Volume) {s} (hs : s ∈ sites hours.dom) (d : Site) :
    HasRegularDerivAlongAt s d (fun z => reader.layer b i z f)
      (Pack.sector (frequency s.a)
        (Packet.ev (target s) (bd (f b i) (target d) d.a))) := by
  have h : HasRegularDerivAlongAt s d (fun z => (target z, z.a)) (target d, d.a) :=
    ((HasRegularDerivAlongAt.id.fst.fst.fst.prod HasRegularDerivAlongAt.id.fst.snd).prod
      HasRegularDerivAlongAt.id.snd).prod HasRegularDerivAlongAt.id.fst.fst.snd
  simp only [layer]
  exact (band_cd (f b i) (x := (target s, s.a)) (to_mike (home hs)) (target d, d.a)).comp
    (f := fun z => (target z, z.a)) h

theorem valid : reader.Valid hours.dom where
  mem _ := mem
  dh k f _ hn := by
    refine (base_cd f hn _).of_eq (congrArg _ ?_)
    cases k
    · exact bd_pd ..
    · exact bd_pd ..
    · exact bd_da ..
  dhL b i k f _ hs := by
    refine (layer_cd b i f hs _).of_eq ?_
    rw [layer]
    refine congrArg _ (congrArg _ ?_)
    cases k
    · exact bd_pd ..
    · exact bd_pd ..
    · exact bd_da ..
  dq b i f _ hs := by
    refine (layer_cd b i f hs _).of_eq ?_
    rw [layer]
    exact congrArg _ (congrArg _ (bd_pd ..))

lemma base_simple (f) {n} (hn : n ∈ nodes hours.dom) :
    reader.base n (simple f) = f n.1 := by
  change Pack.sector _ (Packet.ev n.1 _) = _
  rw [simple_eval f ⟨hn, trivial⟩, Pack.sector_embed]

end Reader

-- We fix one solver context here.
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir] [Play] [Riff]

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] in
lemma reader_patch (l : Load) (b i s) :
    reader.patch wall (story l) b i s = (patch l).via (reader.layer b i s) := by
  rw [patch, V_eq]
  rfl

variable [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
    [MeterLaw] [Cavity.Reference]

omit [EngineLaw] [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
theorem tells {l} (e : Exact l) :
    reader.Tells (pic l) ChamberSolution.charge hours.dom (ChamberSolution.weight l.1)
      page.dom wall (weight l) (story l) (fun i => simple (traceφ l i)) (traceV l) where
  valid := Reader.valid
  maps _ := Reader.mem
  laws := e.laws
  meets := e.meets
  wall {n} hn := by
    refine Eq.trans ?_ (backdrop_eval ⟨hn, trivial⟩)
    have r : (fun f => reader.base n (simple f)) = (TrigonometricField.ev n.1 : Skin → 𝓒) :=
      funext fun f => Reader.base_simple f hn
    rw [← r]
    rfl
  weight b i s hs := by
    rw [Reader.layer, band_ev]
    change Packet.eval _ _ (l.1 • audible (thread b i)) = ↑(_ * _ ^ 2 : 𝓡)
    rw [← algebraMap_smul 𝓒, map_smul, smul_eq_mul, ← band_ev, audible_apply _ (home hs),
      thread_apply b i (home hs)]
    rw [Pack.sector_embed]
    simp [target]
  cell b i s _ := by
    refine Eq.trans ?_ (e.cell b i s s.a)
    have r : (reader.layer b i s : Volume → 𝓒) =
        (fun f => Packet.eval (target s) s.a (f b i)) :=
      funext fun f => (Reader.layer ..).trans (band_ev (f b i) ..)
    rw [reader_patch, r]
    rfl
  traceφ i _ hn := (Reader.base_simple _ hn).trans (e.traceφ i hn)
  traceV i n hn := by
    change ((traceV l i).via (Packet.ev n.1)).via (Pack.sector (frequency n.a)) = _
    rw [e.traceV i hn]
    simp [Trip.via, Trip.r, Trip.z, Trip.a, Pack.sector_embed]

variable [Cavity.RefGood] [Choir.Law] [PagesTheory]

omit [EngineLaw] [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [PlayPrice] [MalletLaw] [MeterLaw]
    [Cavity.RefGood] [Choir.Law] in
theorem Exact.auth {l} (e : Exact l) :
    (pic l).Auth ChamberSolution.charge hours.dom (ChamberSolution.weight l.1) :=
  letI : page.Sound := page_sound
  .of_tells (tells e)

/-! ## Cell values -/

abbrev surround : Set Site := {d | ‖d‖ ≤ scalePowerNorm (-100)}

abbrev tariff := scalePowerNorm 600000

section

variable {E F : Type} {E₀ F₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Regular on sites, with bounds, and analytically dependent
on loads on arcs. -/
structure Audible (f : Load → Site → E) : Prop where
  reg {l} : Take false false l → RegularOn (f l) (sites hours.dom)
  jet {l} : Take false false l → ∀ {s}, s ∈ sites hours.dom → JetBound surround (f l) s tariff
  rig {p} : Arc false false p → ∀ s, Disc fun z => f (p z) s

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff]
    [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
    [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] in
lemma Audible.prod {f : Load → Site → E} {g : Load → Site → F} (a : Audible f) (b : Audible g) :
    Audible (fun l s => (f l s, g l s)) :=
  ⟨fun c => (a.reg c).prod (b.reg c),
    fun c _ hs => (a.jet c hs).prod_same (b.jet c hs),
    fun d s => (a.rig d s).prodMk (b.rig d s)⟩

end

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
    [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
    [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood]
    [Choir.Law] [PagesTheory] in
lemma jet_target (s) : PositiveOrderJetBound surround target s mike.cap := by
  have j : PositiveOrderJetBound surround id s (((ear.cap ×ˢ univ) ×ˢ earY.cap) ×ˢ earQ.cap) := by
    refine PositiveOrderJetBound.id
      ⟨⟨⟨ear.zero_mem_cap, trivial⟩, earY.zero_mem_cap⟩, earQ.zero_mem_cap⟩ ?_
    intro d hd
    simp only [surround, mem_ofPred_eq, Prod.norm_def, max_le_iff] at hd
    exact ⟨⟨⟨hd.1.1.1, trivial⟩, hd.1.2⟩, hd.2⟩
  exact (j.fst.fst.fst.prod j.fst.snd).prod j.snd

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Play] [Riff]
    [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
    [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] in
lemma audible_value (b i) {f n} (h : Scroll f n) (k : n ≤ 22) :
    Audible (fun l s => value b i s (f l)) := by
  have t : RegularOn target (sites hours.dom) :=
    (RegularOn.id.fst.fst.fst.prod RegularOn.id.fst.snd).prod RegularOn.id.snd
  have m : MapsTo target (sites hours.dom) mike.dom := fun _ h => to_mike (home h)
  refine {
    reg := fun _ => ((Packet.angle 0 _).reg.comp t m).cre
    jet := ?_
    rig := ?_
  }
  · intro l c s hs
    let g := Packet.angle 0 (f l b i)
    have hf := ((h.budget c).trans (cost_mono k)).trans (show _ ≤ tariff by trop [])
    exact ((g.jet (m hs)).comp (jet_target s)).cre.mono
      ((Packet.norm_angle_le ..).trans ((strip_norm_le ..).trans hf))
  · intro p d t
    let e : Sound →L[𝓒] 𝓒 := ⟨(Packet.eval (target t) 0).toLinearMap, Packet.continuous_eval _ _⟩
    exact (((h.rig d).apply b).apply i).map (cre.comp (e.restrictScalars 𝓡))

omit [ProtocolLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory] in
lemma cells (b i) : Audible (fun l => (pic l).cell b i) :=
  let at_cell {f n} (h : Scroll f n) (k : n ≤ 22 := by decide) := audible_value b i h k
  let z := at_cell .zero
  let film := ((at_cell rec_u).prod (z.prod (at_cell rec_w))).prod
    ((at_cell rec_m).prod ((at_cell rec_h).prod (at_cell rec_pressure)))
  let thread := (z.prod (at_cell .one)).prod (z.prod (at_cell rec_k))
  (film.prod thread).prod ((at_cell rec_Vr).prod ((at_cell rec_Vz).prod (at_cell rec_Va)))

/-! ### Accessories for the stamp proof -/

abbrev balcony (b : Block) (i : Strip) {s} (hs : s ∈ sites hours.dom) : Test :=
  ⟨b, i, frequency 0, target s, to_mike (home hs)⟩

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
    [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
    [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood]
    [Choir.Law] [PagesTheory] in
lemma balcony_val (b i) {s} (hs : s ∈ sites hours.dom) (f) :
    value b i s f = (balcony b i hs).val f := by
  change cre (Packet.eval _ 0 _) = cre (Pack.sector _ (f b i) _)
  rw [Packet.sector_apply, ← band_ev]
  rfl

section
variable (l : Load)

section

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
    [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
    [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory]

lemma cell_eq (b i) {s s' : Site} (e : target s = target s') :
    (pic l).cell b i s = (pic l).cell b i s' := by
  refine congrArg (patch l).via (funext ?_)
  intro x
  change cre (Packet.eval (target s) 0 _) = cre (Packet.eval (target s') 0 _)
  rw [e]

lemma cell_angle (b i s) : ((pic l).cell b i s).film.v = 0 := value_zero ..

lemma cell_swirl (b i s) : ((pic l).cell b i s).vel.a = 0 := by
  change value _ _ _ (V l).a = _
  rw [V_a, value_zero]

lemma cell_w (b i) {s} (hs : s ∈ sites hours.dom) :
    ((pic l).cell b i s).film.w = cre (breeze l b i (target s)) := by
  change cre (Packet.eval (target s) 0 (audible _)) = _
  rw [← band_ev, audible_apply _ (home hs)]
  rw [Pack.sector_embed]

end

end

/-- Clear region. -/
def vacant (b : Block) (i : Strip) := {q | Skyline.day b i q = 0 ∧ Skyline.night b i q = 0}

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol]
    [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Mallet]
    [ChargingGeometry.Ray] [Finale] [BankGood] [ProtocolLaw] [PlayPrice] [MalletLaw]
    [MeterLaw] [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] in
lemma vacant_closed (b i) : IsClosed (vacant b i) := by
  have c {f} (h : SkyMask f) : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (h.reg.regAt univ_mem).diff.continuousAt
  exact (isClosed_eq (c (SkylineLaw.day_mask b i)) continuous_const).inter
    (isClosed_eq (c (SkylineLaw.night_mask b i)) continuous_const)

open ChamberSolution (Patch)

variable [DriftLaw]

section

variable {g : Site → Patch 𝓡} {s} (j : JetBound surround g s tariff)
include j

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine]
  [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw]
  [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma light : JetBound surround (Patch.light ∘ g) s tariff :=
  ((j.fst.fst.fst.prod_same (j.fst.fst.snd.fst.prod_same (j.fst.fst.snd.snd.fst.prod_same
    (.zero j.nonneg)))).prod_same j.fst.snd).prod_same j.snd

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine]
  [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw]
  [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma drift_gradient {t y p} (hs : Site.ofVec t y p = s) (i) :
    ‖dirDerivWithin univ (asymptoticUnitVec i)
      (Patch.drift ∘ g ∘ Site.ofVec t y) p‖ ≤ scalePowerNorm 601000 := by
  subst s
  let f := Patch.drift ∘ g
  have r := j.fst.fst.fst
  have jet : JetBound surround f (Site.ofVec t y p) tariff :=
    JetBound.vec3 r.fst r.snd.fst r.snd.snd
  have c : HasRegularDerivAlongAt p (asymptoticUnitVec i)
    (Site.ofVec t y) (Site.ofVec 0 0 (asymptoticUnitVec i)) :=
    ((((HasRegularDerivAlongAt.const _).prod (HasRegularDerivAlongAt.id.apply 0)).prod
      (HasRegularDerivAlongAt.id.apply 1)).prod (.const _)).prod
      (HasRegularDerivAlongAt.id.apply 2)
  rw [show Patch.drift ∘ g ∘ Site.ofVec t y = (fun q => f (Site.ofVec t y q)) from rfl,
    (c.after f jet.reg).eqn]
  let d := Site.ofVec 0 0 (asymptoticUnitVec i)
  have e (k) : ‖asymptoticUnitVec i k‖ ≤
    1 := by simp [asymptoticUnitVec, Pi.single_apply]; split <;> simp
  have a : ‖d‖ ≤ 1 := by simp [d, Site.ofVec, Node.ofVec, Prod.norm_def, e]
  have b := (jet.dirDerivWithin_of_ball_subset (r := scalePowerNorm (-100)) (Real.exp_pos _)
    (fun x hx => by simpa [Metric.mem_closedBall] using hx) d).norm
  exact b.trans (by trop [a])

end

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump] [EngineLaw]
  [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
  [MeterLaw] [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma open_hours : IsOpen hours.dom := hours.tile.isOpen

open ChamberSolution (Close)

namespace Take
variable {l : Load} (c : Take false false l)
include c

/-! ## Periods and stitching -/

omit [ProtocolLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma meridian (b i) (s : Site) :
    (pic l).cell b i (s + ((((0, 1), 0), 0), 0)) = (pic l).cell b i s := by
  refine patch_congr ?_
  intro x n h
  change cre (Packet.eval (target s + Frame.ez) 0 _) = cre (Packet.eval (target s) 0 _)
  rw [← band_ev, ← band_ev]
  obtain ⟨r, a, e⟩ := h.extend c b i
  rw [e]
  exact congrArg cre (congrArg _ (Pack.ext fun j =>
    a.period_sample (c.bound b i) (c.clear b i).period j _))

omit [ProtocolLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma seams (j j' : Mouth) (k : Kiss j.F j'.F) (e : j.e = j'.e) {n} (hn : n ∈ nodes hours.dom) :
    (pic l).cell j.F.block j.F.strip ((n, j.F.y), j.F.atQ j.e) =
      (pic l).cell j'.F.block j'.F.strip ((n, j'.F.y), j'.F.atQ j'.e) := by
  refine patch_congr ?_
  intro x _ hx
  have m := to_ear (x := n.1) ⟨hn, trivial⟩
  change cre (Packet.eval (j.pt _) 0 _) = cre (Packet.eval (j'.pt _) 0 _)
  rw [← band_ev, ← band_ev, ← j.ev m, ← j'.ev m, hx.hem c j j' k e]

/-! ## The clear region

The `vacant` (closed) region contains the support of vertical drift.
This is where the stability estimates rely on meridian stability
of the base solution: near this region our chart drift in the meridian
variables agrees with that one (`agree`).
-/

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [BankGood] [SkylineLaw] [ProtocolLaw]
  [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma silent (b i) {s} (hs : s ∈ sites hours.dom)
    (q : s.q ∉ vacant b i ∨ 2/3 ≤ s.t) : ((pic l).cell b i s).film.w = 0 := by
  rw [cell_w l b i hs, (c.report b i).verified.wind_zero (home hs) _, map_zero]
  rcases q with q | q
  · exact (not_and_or.mp q).imp_right .inl
  · exact .inr (.inr q)

omit [Choir.Law] [PagesTheory] [DriftLaw] in
lemma cell_quiet (b i) {s} (hs : s ∈ sites hours.dom)
    (q : s.q ∈ qBand.rims) : ((pic l).cell b i s).film.w = 0 := by
  change cre (Packet.eval (target s) 0 (w l b i)) = 0
  have h : Packet.ev (target s) (w l b i) = 0 :=
    c.exact.quiet _ (Reader.mem (n := s.node) hs.1) b i _ hs.2.1 _ hs.2.2 q
  rw [← band_ev, h, map_zero, map_zero]

omit [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma off (b i) {s} (hs : s ∈ sites hours.dom) (ho : s.q ∉ (dial b i).ang) :
    ((pic l).cell b i s).film.u =
      cre ((avgCo b i (spool l b i).co).vel (spool l b i).note.ub (target s)) /
      MovingLoop.g s.node.1 := by
  let T := balcony b i hs
  have r : T.Reads (u l) _ := T.invG.mul (c.reads T rec_speed)
  change value b i s (u l) = _
  rw [balcony_val b i hs, r.val, div_eq_inv_mul]
  congr 1
  have a := (c.report b i).u_off.vel (c.work b i).ticket.draft.voice
  rw [Test.val, speed, c.eval_read, Packet.sector_apply,
    Reel.v, a (home hs) ho, Pack.sector_embed]

omit [ProtocolLaw] [MalletLaw] [Cavity.RefGood] [PagesTheory] [DriftLaw] in
lemma agree (b i) {y} (hy : y ∈ yBand.dom) {t} (ht : t ∈ hours.dom)
    {p : AsymptoticVector3} (hp : p ∈ qBand.space) (hv : p 2 ∈ vacant b i) :
    ∀ᶠ q in 𝓝 p, (spool l b i).note.drift (avgCo b i (spool l b i).co) y t (q 0, q 2) =
      ((pic l).drift b i y t q 0, (pic l).drift b i y t q 2) := by
  have ha : p 2 ∉ (dial b i).ang := fun e =>
    zero_ne_one (hv.1.symm.trans (SkylineLaw.gate_day (ang_gate e)))
  have n := (continuous_apply 2).continuousAt (x := p)
    ((dial b i).ang_closed.isOpen_compl.mem_nhds ha)
  filter_upwards [qBand.open_space.mem_nhds hp, n] with q hq ho
  have hs : Site.ofVec t y q ∈ sites hours.dom := ⟨ht, hy, hq⟩
  exact Prod.ext (c.off b i hs ho).symm (cell_w l b i hs).symm

/-! ## Geometry of the picture, and noncollapse for actual performances -/

omit [Choir.Law] [PagesTheory] [DriftLaw] in
lemma sign (b i) {s} (hs : s ∈ sites hours.dom) :
    0 < ((pic l).cell b i s).thread.k := by
  let T := balcony b i hs
  change 0 < value b i s (k l)
  rw [balcony_val b i hs]
  have p : 0 < (T.pos l).1 := MovingLoop.pos_chart (MovingLoop.height_mem (c.arg_ok T))
  apply (mul_pos_iff_of_pos_left p).mp
  have e := (c.pos_r T).mul (T.reads c.exact.lift_k.real)
  rw [c.exact.radius] at e
  rw [e.compare .one]
  exact zero_lt_one

variable (a : Actual l)
include a

omit [MovingLoop.Room] [BankJump] [EngineLaw] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma pos_width (b i) {s} (hs : s ∈ sites hours.dom) :
    0 < (balcony b i hs).val (width l) ∧
    scalePowerNorm (-20010) ≤ ‖(balcony b i hs).val (width l)‖ := by
  rw [Test.val, width, c.eval_read, Packet.sector_apply]
  have h := (c.report b i).positive (a b i)
  let x := (balcony b i hs).place l
  have hx := c.place_ok (balcony b i hs)
  have r := (c.work b i).price.D.real
  rw [show (balcony b i hs).χ = frequency 0 from rfl, band_ev]
  change 0 < cre (Packet.eval x 0 (spool l b i).note.D) ∧
    _ ≤ ‖cre (Packet.eval x 0 (spool l b i).note.D)‖
  refine ⟨h.eval_pos r hx _, ?_⟩
  rw [Packet.eval_real_norm r, h.eval_norm hx]
  exact h.lower hx

omit [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw]
  [Cavity.RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma pos_mass (b i) {s} (hs : s ∈ sites hours.dom) :
    0 < ((pic l).cell b i s).film.m ∧
    scalePowerNorm (-20010) ≤ ‖((pic l).cell b i s).film.m‖ := by
  let T := balcony b i hs
  have r : T.Reads (m l) _ := T.metric.mul (c.reads T rec_width)
  change 0 < value b i s (m l) ∧ _ ≤ ‖value b i s (m l)‖
  rw [balcony_val b i hs, r.val]
  obtain ⟨p, q⟩ := c.pos_width a b i hs
  refine ⟨mul_pos (MovingLoop.g_pos _) p, ?_⟩
  rw [norm_mul]
  exact q.trans (le_mul_of_one_le_left (norm_nonneg _) (MovingLoop.one_le_g _))

omit [Choir.Law] [PagesTheory] [DriftLaw] in
lemma dense : (pic l).Dense hours.dom ChamberSolution.fare where
  positive b i _ hs := (c.pos_mass a b i hs).1
  lower b i _ hs := by trop [(c.pos_mass a b i hs).2]
  sign := c.sign

/-! ## Flow bounds and stamp -/

omit [Choir.Law] [DriftLaw] in
lemma stalls (b i) {y} (hy : y ∈ yBand.dom) :
    qBand.Stalls hours.dom ((pic l).drift b i y)
      (Close.m ⟨pic l, b, i, y⟩) (vacant b i) (scalePowerNorm 601000) := by
  let d : Close := ⟨pic l, b, i, y⟩
  have s : d.Slice hours.dom := {
    run := ⟨open_hours, hours.ordConnected⟩
    y := hy
    cell := (cells b i).reg c
    auth := ⟨_, _, fun t ht => ⟨_, open_hours, ht, c.exact.auth⟩⟩
  }
  have m {t p} (ht : t ∈ hours.dom) (hp : p ∈ qBand.space) :
      Site.ofVec t y p ∈ sites hours.dom := ⟨ht, hy, hp⟩
  refine {
    open_I := open_hours
    ord := hours.ordConnected
    duration := fun _ => hours.norm_le
    closed_C := vacant_closed ..
    one_le := by trop []
    reg := s.reg_v
    reg_J := s.reg_m
    angle := fun _ _ _ _ => cell_angle ..
    stall := fun _ ht _ hp a => c.silent b i (m ht hp) (a.imp_right (le_trans (by norm_num)))
    continuity := ?_
    lower := fun _ ht _ hp => le_trans (by trop []) (c.pos_mass a b i (m ht hp)).2
    upper := fun _ ht _ hp => ((cells b i).jet c (m ht hp)).fst.fst.snd.fst.norm.trans (by trop [])
    gradient := fun _ ht _ hp => drift_gradient ((cells b i).jet c (m ht hp)) rfl
  }
  intro t ht p hp
  change dirDerivWithin univ (1, d.v (t, p)) d.m (t, p) +
    cdiv univ (Function.curry d.v t) p * d.m (t, p) = 0
  rw [s.mass_eq ⟨ht, hp⟩, mul_comm _ (d.m (t, p)), neg_mul]
  exact neg_add_cancel _

lemma ferries (b i) {y} (hy : y ∈ yBand.dom) :
    qBand.Ferries hours.dom ((pic l).drift b i y) ChamberSolution.fare := by
  have f := DriftLaw.clearBound (c.report b i).blank (c.report b i).audit hy
  exact ((c.stalls a b i hy).ferries f (by trop []) (fun _ ht _ _ => c.agree b i hy ht)).mono
    Subset.rfl (by trop [])

theorem stamp : (pic l).Stamp ChamberSolution.charge 1 hours.dom l.1 ChamberSolution.fare where
  auth _ ht := ⟨_, open_hours, ht, c.exact.auth⟩
  reg b i := (cells b i).reg c
  heavy b i _ hs := by
    refine (JetBound.mono_set ((cells b i).jet c hs) ?_).mono ?_
    · intro d h
      change ‖d‖ ≤ _ at h ⊢
      trop [h]
    · trop []
  light b i _ hs :=
    ((light ((cells b i).jet c hs)).mono_set fun _ h => le_trans h.1 (by trop [])).mono
      (by trop [])
  meridian b i s _ := c.meridian b i s
  angle b i s _ := cell_eq _ _ _ (by ext <;> simp [target, Site.node, Site.y, Site.q])
  quiet := c.cell_quiet
  marker b i _ hs h _ := c.silent b i hs (.inl fun hv => one_ne_zero (h.symm.trans hv.2))
  ferries := c.ferries a

end Take

end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
