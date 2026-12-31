module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Rise
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Calendar
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# The long flight

Paper II A14 retarded update. Solve for layer state and vacuum jumps
as corrections to seed data.

* The seed state uses launch data; mask slip, and for mass mask only the perturbation
  about a free background. For the seed vacuum use a retiming, and add the
  incident branch. `sunk` are the charges paid on the seeds, in particular
  recovering the jumps of the seed vacuum.
* Key trick for the latter estimates: do a "ghost" reconstruction, using
  the launch vacuum before retiming; get bounds as usual on the full interval
  (only estimates needed), and on an early interval also exact equations
  (using the given launched solution). Then compute jump charges on that
  early interval and extend by retiming!
* Iterate corrections. The iteration reconstructs a story on each trial,
  computes charges due (RHS of drive/jump equations minus sunk),
  integrates retardedly. We get rigidity and self-mapping of the box strictly;
  apply the box lemma.
* Separately track the exact properties; on a slightly shorter early interval,
  matching to launch implies vanishing of the charges due (in snapshot form).
  Hence this matching persists at every update, and then at the fixed
  point we get exact equations on the entire interval.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

/-! ## Definitions -/

open Filter Topology
open scoped Pointwise

section

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

namespace Data

variable (d : Data)

abbrev weight : Fleet := d.1.weight
abbrev original : Tale := d.1.story
abbrev inherited : Weather := d.1.air
abbrev incident : Air Sky := d.2

abbrev common : Weather := fun _ => d.incident
abbrev free : Fleet := d.1.free

abbrev height := d.original.inner.h
def slip := page.lift mask * (d.original.film.u - reel.free)
def perturb := page.lift mask * (d.original.film.m - d.free)

abbrev buoy (f : Base) := reel.ri * reel.wall.area page.dx f

/-- Seed state. -/
def seed : Cargo :=
  .mk (buoy d.height) d.slip 0 (d.free + d.perturb) 0 0

/-- Ghost reconstruction before retiming. This will agree with an
exact solution through `keep`. -/
def reconstruction := restore d.weight d.seed d.inherited

def claim := request d.reconstruction d.inherited

/-- Seed vacuum. -/
def background := Rewind.wind d.inherited + d.common

/-- Sunk charges seed the RHS. -/
def sunk : Trial := (reel.flow page d.seed, Rewind.bill d.claim)

variable (t : Trial)

def state := d.seed + t.1
def wind := d.background + t.2.shore

def story : Tale := restore d.weight (d.state t) (d.wind t)

/-- Charges to be paid for via retarded integration. -/
def due : Trial := charges d.weight (d.story t) (d.wind t) - d.sunk

/-- Iteration on corrections. -/
def update : Trial := rise (d.due t)

def run := boxLimit d.update

def output : Song := .mk (d.story d.run) (d.wind d.run) d.run.2

abbrev Ready (d : Data) := d ∈ port

structure Family (d : 𝓡 → Data) : Prop where
  disc : Disc d
  ok (z) : ‖z‖ < 1 → d z ∈ port

/-! ## Estimates on disc families -/

variable [PagesTheory] [Memory.Theory]

omit [EmissionCurve.Props] [Theory] in
private theorem round (f) (hf : page.da f = 0) : page.da (buoy f) = 0 := by
  simp only [buoy, Wall.area, Wall.gSlope, pow_succ, pow_zero, one_mul, page.da_mul,
    map_add, map_sub, map_smul, da_ri, da_R, da_nr, da_nz, da_g, ← page.dx_da,
    hf, mul_zero, zero_mul, map_zero, sub_self, smul_zero, add_zero]

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
private theorem along_zero : reel.along page 0 = 0 := by
  simp only [Reel.along, map_zero, mul_zero, add_zero]

namespace Family
variable {d : 𝓡 → Data} (h : Family d)
include h

section

omit [PagesTheory] [Theory]

theorem launch {z} (hz : ‖z‖ < 1) : (d z).1.Good := (h.ok z hz).1
theorem incoming {z} (hz : ‖z‖ < 1) : Incoming (d z).incident := (h.ok z hz).2

theorem weight : Fit (fun z => (d z).weight) (fun _ => scalePowerNorm (-100)) :=
  ⟨h.disc.fst.fst.fst, fun _ hz => (h.launch hz).basis.tension⟩

private theorem original : Disc (fun z => (d z).original) := h.disc.fst.snd.fst
private theorem free_disc : Disc (fun z => (d z).free) := h.disc.fst.fst.snd
private theorem inherited : Disc (fun z => (d z).inherited) := h.disc.fst.snd.snd

theorem height : Fit (fun z => (d z).height) (fun _ => scalePowerNorm (-0.85)) :=
  ⟨h.original.snd.fst.fst, fun _ hz => (h.launch hz).inner⟩

end

theorem slip : Fit (fun z => (d z).slip) (fun _ => scalePowerNorm (-1.75)) :=
  ⟨(Disc.const (page.lift mask)).mul
      (h.original.fst.fst.fst.fst.sub (Disc.const reel.free)),
    fun _ hz => Mask.layer (h.launch hz).u (fun _ => by trop [])⟩

omit [PagesTheory] [Theory] in
theorem free : Fit (fun z => (d z).free) (concentrated absolute.mass) :=
  ⟨h.free_disc, fun _ hz => Load.mono (A := Fleet) (h.launch hz).basis.budget
    (fun _ _ => by dsimp only [patches, concentrated, ink]; split <;> trop [])⟩

theorem perturb : Fit (fun z => (d z).perturb) (concentrated (fun _ => scalePowerNorm (-0.65))) :=
  ⟨(Disc.const (page.lift mask)).mul (h.original.fst.fst.snd.fst.sub h.free_disc),
    fun _ hz => Load.mono (A := Fleet)
      (Mask.layer (h.launch hz).m (fun _ => by unfold patches; split <;> trop []))
      (fun _ _ => by dsimp only [patches, concentrated, ink]; split <;> trop [])⟩

section

omit [PagesTheory] [Theory]

theorem da_height : ∀ z, ‖z‖ < 1 → page.da (d z).height = 0 :=
  fun _ hz => (h.launch hz).inner_da

theorem transport : ∀ z, ‖z‖ < 1 → reel.along page (d z).free = 0 :=
  fun _ hz => (h.launch hz).basis.transport

private theorem buoy_fit : Fit (fun z => (d z).seed.H) (fun _ => scalePowerNorm (-0.85)) :=
  let l := (R_fit.mul g_fit).mul h.height
  let q := (((nr_fit.mul g_fit).add (R_fit.mul slope_fit)).mul (h.height.pow 2)).half
  let c := ((nr_fit.mul slope_fit).mul (h.height.pow 3)).third
  (ri_fit.mul ((l.add q).add c)).pad (by toll)

end

theorem stowed : Stowed (fun z => (d z).seed) absolute where
  H := h.buoy_fit.pad (by toll)
  angle := (Fit.zero.pad (by toll)).congr (fun z hz => (round _ (h.da_height z hz)).symm)
  w := h.slip.padL (by toll)
  ell := Fit.zero.padL (by toll)
  m := h.free.add' (h.perturb.padL (by toll))
  X := Fit.zero.padL (by toll)
  A := Fit.zero.padL (by toll)

theorem flow : Stowed (fun z => reel.flow page (d z).seed) source where
  H := h.buoy_fit.dt.pad (by toll)
  angle := (Fit.zero.pad (by toll)).congr fun z hz => by
    change 0 = page.da (page.dt (buoy _))
    rw [← page.dt_da, round _ (h.da_height z hz), map_zero]
  w := h.slip.along.padL (by toll)
  ell := (Fit.zero.padL (by toll)).congr fun _ _ => along_zero.symm
  m := (h.perturb.along.padL (by toll)).congr fun z hz => by
    change _ = reel.along page ((d z).free + _)
    rw [along_add, h.transport z hz, zero_add]
  X := (Fit.zero.padL (by toll)).congr fun _ _ => along_zero.symm
  A := (Fit.zero.padL (by toll)).congr fun _ _ => along_zero.symm

theorem mass {t} (ht : Stowed t allowance) :
    Fit (fun z => ((d z).seed + t z).m - (d z).free) strayMass :=
  let p := (h.perturb.add ht.m).padL (b := strayMass) (by
    intro x hx
    unfold concentrated ink strayMass patches
    split <;> trop [hx])
  p.congr fun z _ => by
    change _ + (t z).m = (d z).free + (d z).perturb + (t z).m - _
    rw [add_assoc, add_sub_cancel_left]

section

omit [PagesTheory] [Theory]

private theorem ghost_size (b) :
    AirFit (fun z => (d z).inherited b) (fun _ => scalePowerNorm (-0.90))
      (fun _ => scalePowerNorm (-1.93)) :=
  AirFit.of_aloft (h.inherited.apply b) (fun _ hz => (h.launch hz).air b)

private theorem level (b) {z} (hz : ‖z‖ < 1) : ((d z).inherited b).via column.da = 0 :=
  (h.launch hz).air_da b

theorem ghost (b) : Clear (fun z => (d z).inherited b) := by
  refine ⟨(h.ghost_size b).pad (by toll) (by toll), ?_⟩
  have p : Fit (fun _ => (0 : Sky)) (decay 1.88) := Fit.zero.padC (by toll)
  have v : Fit (fun _ => (0 : Sky)) (angle (decay 1.87)) := Fit.zero.padC (by toll)
  exact ⟨p.congr (fun _ hz => congrArg Air.φ (h.level b hz).symm),
    v.congr (fun _ hz => congrArg (fun a => a.v.r) (h.level b hz).symm),
    v.congr (fun _ hz => congrArg (fun a => a.v.z) (h.level b hz).symm),
    v.congr (fun _ hz => congrArg (fun a => a.v.a) (h.level b hz).symm)⟩

end

theorem ghostScan :
    Scan (fun z => (d z).weight) (fun z => (d z).seed)
      (fun z => (d z).inherited) (fun z => (d z).reconstruction) :=
  restore_scan h.weight h.stowed h.ghost

theorem claim : Change.Bid (fun z => (d z).claim) feed.pot feed.flux :=
  h.ghostScan.charged.change

omit [PagesTheory] [Theory] in
/-- Estimate the common incident branch too. -/
theorem incident : Clear (fun z => (d z).incident) :=
  let a := AirFit.of_aloft (f := fun z => (d z).incident)
    h.disc.snd (fun _ hz => (h.incoming hz).size)
  (a.pad (by toll) (by toll)).clear

omit [PagesTheory] [Theory] in
theorem background (b) : Clear (fun z => (d z).background b) :=
  (Rewind.clear (h.ghost b)).add h.incident

theorem sunk : Band (fun z => (d z).sunk) feed :=
  ⟨h.flow, Rewind.fits h.claim⟩

variable {t : 𝓡 → Trial}

theorem scan (ht : Band t standard) :
    Scan (fun z => (d z).weight) (fun z => (d z).state (t z))
      (fun z => (d z).wind (t z)) (fun z => (d z).story (t z)) :=
  restore_scan h.weight (h.stowed.add ht.state.widen)
    (fun b => (h.background b).add (reply_clear ht.change b))

/-- Update wins strictly on the box, even on analytic families. -/
theorem update (ht : Band t standard) : Band (fun z => (d z).update (t z)) strict :=
  rise_strict ((h.scan ht).charged.sub h.sunk)

end Family

/-! ## Solving -/

namespace Ready
variable {d : Data} (h : Ready d)
include h

omit [PagesTheory] [Theory] in
theorem family : Family (fun _ => d) := ⟨Disc.const _, fun _ _ => h⟩

theorem effective {t} (ht : t ∈ standard.box) :
    Effective d.weight (d.state t) (d.wind t) (d.story t) :=
  (h.family.scan (.const ht)).effective (z := 0) (by simp)

theorem strict : Set.MapsTo d.update standard.box (tiny • standard.box) :=
  fun _ ht => strict_subset ((h.family.update (.const ht)).mem 0 (by simp))

theorem maps : Set.MapsTo d.update standard.box standard.box :=
  fun _ ht => standard_box.smul_subset norm_tiny.le (h.strict ht)

theorem iter_mem (n : ℕ) : d.update^[n] 0 ∈ standard.box :=
  h.maps.iterate n standard_box.zero

end Ready

/-- Existence by strict self-mapping and rigidity, resulting in a
rigid operator. -/
theorem solver : RigOn run port ∧ ∀ d ∈ port,
    d.run ∈ standard.box ∧ d.update d.run = d.run ∧
    Tendsto (fun n => d.update^[n] 0) atTop (𝓝 d.run) := by
  have rig : RigOn (Function.uncurry update) (port ×ˢ standard.box) := by
    intro p disc valid
    exact (Family.update ⟨disc.fst, fun z hz => (valid z hz).1⟩
      (Band.of_mem disc.snd (fun z hz => (valid z hz).2))).disc
  obtain ⟨r, h⟩ := standard_box.boxLimit_spec update rig norm_tiny
    (fun _ hd _ ht => Ready.strict hd ht)
  refine ⟨r, fun d hd => ?_⟩
  obtain ⟨m, fix, lim⟩ := h d hd
  exact ⟨standard_box.smul_subset norm_tiny.le m, fix, lim 0 standard_box.zero⟩

theorem Family.result {d} (h : Family d) : Band (fun z => (d z).run) standard :=
  .of_mem (solver.1 h.disc h.ok)
    (fun z hz => (solver.2 _ (h.ok z hz)).1)

/-! ## Exactness -/

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] [Theory] in
theorem patch (s : 𝓡) : page.Patch (before s) :=
  ⟨win.slab.isOpen.inter (isOpen_Iio.preimage continuous_fst),
   fun _ h => h.1⟩

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
theorem neutral : leap d.common = 0 := Prod.ext (sub_self _) (sub_self _)

namespace Ready

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] [Theory] in
private theorem sub : overlapPatch ⊆ keep :=
  fun _ hx => ⟨hx.1, hx.2.trans overlap_lt_hold⟩

variable {d} (h : Ready d)
include h

omit [PagesTheory] [Theory] in
theorem old : Exact keep d.weight d.original d.inherited :=
  h.1.exactOld.mono (fun _ hx => ⟨hx.1, hx.2.trans hold_lt_covered⟩)

omit [Theory] in
theorem seed : page.SpoolEq keep d.seed (reel.read page d.original) :=
  have m {x} (hx : x ∈ keep) : page.ev x mask = 1 := Mask.one hx
  have l (f) : page.Layer keep (page.lift mask * f) f := by
    intro x hx c i y hy q hq
    rw [map_mul, page.lev_lift _ _ _ hx.1 hy hq, m hx, one_mul]
  ⟨.refl, l _, .of_eq (show 0 = _ * d.original.film.v by rw [h.1.v, mul_zero]),
    (Page.Layer.refl.add (l _)).right (add_sub_cancel ..),
    .of_eq h.1.wx.symm, .of_eq (show 0 = d.original.thread.wa - 1 by rw [h.1.wa, sub_self])⟩

theorem ghost_solution : Exact keep d.weight d.reconstruction d.inherited :=
  ((h.family.ghostScan.effective (z := 0) (by simp)).agree (patch _) h.old h.seed (fun _ => .refl)).2

/-- The ghost charges for jumps are correct through `keep`. -/
theorem jumps : (edgeRate (leap d.inherited)).Agrees keep d.claim.edge :=
  h.ghost_solution.jumps (patch _)

theorem calm : Calm whole d.background :=
  fun b => (Rewind.calm h.ghost_solution.vacuum b).add h.2.vacuum

omit [PagesTheory] [Theory] in
theorem base : d.background.Agrees overlapPatch d.inherited := by
  rw [← add_zero d.inherited]
  exact (Rewind.agrees _).add (fun _ => h.2.old)

/-- Thus the retimed jump charges are correct everywhere (incident
is common to both sides). -/
theorem paid : edgeRate (leap d.background) = d.sunk.2.edge := by
  rw [background, leap_add, d.neutral, add_zero]
  exact Rewind.paid h.jumps

section
variable {t : Trial}

omit [Theory] in
theorem state (q : Dormant t) :
    page.SpoolEq overlapPatch (d.state t) (reel.read page d.original) := by
  rw [← add_zero (reel.read page d.original)]
  exact spool_add (h.seed.mono sub) q.1

omit [PagesTheory] [Theory] in
theorem wind (q : Dormant t) : (d.wind t).Agrees overlapPatch d.inherited := by
  rw [← add_zero d.inherited]
  exact h.base.add (Change.silent q.2.1 q.2.2)

variable (ht : t ∈ standard.box)
include ht

theorem overlap_solution (q : Dormant t) :
    page.StoryEq overlapPatch (d.story t) d.original ∧
    Exact overlapPatch d.weight (d.story t) (d.wind t) :=
  (h.effective ht).agree (patch _) (h.old.mono sub) (h.state q) (h.wind q)

theorem account :
    rate (watch (d.state t) (d.wind t)) = snap d.sunk + rate (snap t) := by
  have w : watch (d.state t) (d.wind t) = watch d.seed d.background + snap t :=
    Prod.ext rfl ((leap_add d.background _).trans (congrArg (_ + ·) (Change.Sheet.leaps ht.2)))
  have paid : rate (watch d.seed d.background) = snap d.sunk := Prod.ext rfl h.paid
  rw [w, rate_add, paid]

/-- Invariance step for the exact matching on overlap: a dormant trial
leads to reconstruction of an exact solution on overlap. Thus we have
the drive equations there, hence charges due vanish (as snapshot). -/
theorem dormant_due (q : Dormant t) : Dormant (d.due t) := by
  have e := (h.overlap_solution ht q).2.equations (patch _)
  rw [(h.effective ht).read, h.account ht] at e
  have r := Snapshot.Agrees.rate q (patch _)
  rw [rate_zero] at r
  have i := e.symm.trans (Snapshot.Agrees.refl.add r)
  rw [add_zero] at i
  rw [Dormant, due, snap_sub]
  exact i.sub

end

theorem iter (n : ℕ) : Dormant (d.update^[n] 0) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (integrate (h.dormant_due (h.iter_mem n) ih)).1

theorem dormant : Dormant d.run :=
  Dormant.closed.mem_of_tendsto (solver.2 _ h).2.2 (Eventually.of_forall h.iter)

theorem oldStory : page.StoryEq overlapPatch (d.story d.run) d.original :=
  (h.overlap_solution (solver.2 _ h).1 h.dormant).1

theorem oldAir : (d.wind d.run).Agrees overlapPatch d.inherited :=
  h.wind h.dormant

theorem proper : Exact page.dom d.weight (d.story d.run) (d.wind d.run) := by
  obtain ⟨mem, fix, _⟩ := (solver.2 _ h)
  refine (h.effective mem).proper page.patch_dom
    (fun b => (h.calm b).add (Change.vacuum _ b)) ?_
  have r : rate (snap (d.update d.run)) = snap (d.due d.run) :=
    (integrate (h.dormant_due mem h.dormant)).2
  rw [fix, due, snap_sub] at r
  rw [h.account mem, r, add_sub_cancel]
  exact .refl

end Ready
end Data

/-! ## Returning the solver -/

variable [PagesTheory] [Memory.Theory]

namespace Scan

variable {a : 𝓡 → Fleet} {y : 𝓡 → Cargo} {v : 𝓡 → Weather} {s : 𝓡 → Tale}
  (h : Scan a y v s)
include h

omit [PagesTheory] [Theory] in
theorem sky {z} (hz : ‖z‖ < 1) : AirBounds (v z) :=
  ⟨fun b => (h.air b).size.aloft hz, fun b => (h.air b).angle.aloft hz⟩

theorem film {z} (hz : ‖z‖ < 1) {f} (m : Load.earn ((y z).m - f) strayMass) :
    FilmBounds f (s z) where
  u := h.read.w.earn z hz
  v := h.angular.earn z hz
  m := by
    change Load.earn ((s z).film.m - f) strayMass
    rw [(h.built z).m]
    exact m
  h := h.film_h.earn z hz
  h_da := h.film_da_h.earn z hz
  press := h.press.earn z hz
  wx := h.wx.earn z hz
  wa := h.read.A.earn z hz
  k := h.Rk.earn z hz
  height b := (h.height b).earn z hz
  height_da b := (h.height_da b).earn z hz
  rimPress b := (h.rim_press b).earn z hz

end Scan

namespace Data

variable (d : Data)

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
theorem mix : d.output.Mix d.1 d.2 := by
  intro b p hp
  let here := Packet.ev p (b := win.slab.sky)
  have at_p (f) : here (Rewind.high f) = Packet.ev (redux p) f :=
    Rewind.high_ev hp.1 hp.2 f
  have e : (Rewind.wind d.inherited b).via here =
      (d.inherited b).via (Packet.ev (redux p)) :=
    congrArg ((d.inherited b).via ·) (funext at_p)
  change (Rewind.wind d.inherited b + d.incident + d.run.2.shore b).via here = _
  rw [via_add, via_add, e]
  rfl

namespace Family

variable {d : 𝓡 → Data} (h : Family d)
include h

theorem outputDisc : Disc (fun z => (d z).output) :=
  let s := h.scan h.result
  s.report.prodMk ((Disc.pi fun b => (s.air b).disc).prodMk h.result.disc.snd)

end Family

namespace Ready

variable {d} (h : Ready d)
include h

theorem outputGood : d.output.Good d.1 :=
  let r := h.family.result
  let s := h.family.scan r
  have nz : ‖(0 : 𝓡)‖ < 1 := by simp
  ⟨h.proper, s.sky nz, s.film nz ((h.family.mass r.state).earn 0 nz),
   (solver.2 _ h).1.2, h.dormant.2.1, h.dormant.2.2, h.oldAir, h.oldStory⟩

end Ready
end Data

theorem pilot : Pilot where
  flies := ⟨_, (fun _ h m => Data.Family.outputDisc ⟨h, m⟩),
    fun d h => ⟨Data.Ready.outputGood h, d.mix⟩⟩

end

public theorem pilotStep [Memory.Theory] [FiberEquations.PagesTheory] :
    WStep (FarApart EmissionCurve.Props LayoutBounds) (: Pilot) := by
  filter_upwards with p
  intros
  exact pilot

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
