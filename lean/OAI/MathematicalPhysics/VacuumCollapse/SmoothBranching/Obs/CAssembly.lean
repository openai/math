module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.C
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.PinLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Stamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath

/-!
# Observable assembly for the crease horizon

Here we have a simpler E entry and accounting due to the single
trapped pole (`Tame.one_pole`). This file connects that to the
general I machinery and first-flight theory, and the calendar/reading
laws; cf. `KitAPI` for A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
noncomputable section

namespace Single

open Set Filter Topology World
open Flight EGain
open Bichar (Met)
open scoped ContDiff

section

/-! ## Crossing rates -/

variable [Lor.PathTheory] {w : Workspace} {B : Set w.N} {gi ge : Met}
  (f : w.Frame) (b : w.Pre B)
  (im : BoxMatch w.g w.ic iCoords gi)
  (em : BoxMatch w.g w.ec w.ann ge)
  (full : eCoords ⊆ w.ann)

include f b em full

/-- From world pre to the predictable-side condition used for costs in E. -/
lemma within : w.ec '' (w.E ∩ B) ⊆ safe ge := by
  rintro _ ⟨x, ⟨xe, xb⟩, rfl⟩
  obtain ⟨T, finite⟩ := b.finite_E x ⟨xb, xe⟩
  refine ⟨f.ann_sub (f.ebox.mapsTo xe), T, fun y c => ?_⟩
  have cy := em.causal_symm f.ebox (c.mono full)
  rw [f.same.causal_rel, w.ec.left_inv (f.ebox.source xe)] at cy
  have hy := finite _ cy
  rwa [Workspace.t, w.ec.right_inv (f.ebox.target (full c.left_mem))] at hy

include im

lemma hear {p : V 4} {x : w.N} (xe : x ∈ w.E) (xb : x ∈ B)
    (r : Signal.Relay gi ge iCoords eCoords p (w.ec x)) :
    w.h.Chron w.P (w.ic.symm p) x := by
  obtain ⟨t, a, rad, c, d⟩ := r
  have ci := im.chron_symm f.ibox c
  have de := em.chron_symm f.ebox (d.mono full)
  rw [f.same.chron, (f.rim_eq (show 0 ≤ t from c.right_mem.1) rad).2] at ci
  rw [f.same.chron, w.ec.left_inv (f.ebox.source xe)] at de
  have ew : w.E ⊆ w.W :=
    fun _ h => (f.e_union.subset (Or.inl h)).1
  have past : w.h.PastSet w.E (w.E ∩ B) :=
    fun _ _ ca h => ⟨ca.left_mem, b.pastSet (ca.mono ew) h.2⟩
  have tail := past.chron (f.good.mono (subset_univ _)) de ⟨xe, xb⟩
  have sub : w.E ∩ B ⊆ w.P :=
    fun _ h => f.e_phys ⟨h.1, b.closure_subset (subset_closure h.2)⟩
  exact (ci.mono f.i_subset).trans (tail.mono sub)

lemma rates {p : Emitter.Profile} (hp : 0 < p.P)
    {z : Bichar.Phase} (beacon : Beacon gi ge p.P p.x {z.1})
    {U W : ℕ → ℝ} (price : BlockCost ge p.P z U)
    (zero : W 0 = U 0) :
    Rates w p B ge U W (fun _ k => k = 0) := by
  have sub := within f b em full
  constructor
  · intro k
    obtain ⟨K,hK,V,hV,go⟩ := beacon.transfer hp rfl
    obtain ⟨ε,hε,neigh⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨D,hD,late⟩ := price.delay k hε
    refine ⟨D,hD,K,hK,?_⟩
    filter_upwards [go,late] with n relay est x y yb ca slow e through eq a ha
    refine hear f b im em full ca.right_mem yb ?_
    have yu := f.ann_sub (f.ebox.mapsTo ca.right_mem)
    rw [← eq] at yu ⊢
    refine relay _ ha _ ⟨neigh (est _ ?_ _ (through.mono (fun _ h => (sub h).1))), ?_⟩
    · exact (le_sub_comm.mp slow.le)
    · simpa using yu.2
  · intro k
    obtain ⟨C, hC⟩ := price.cost k
    refine ⟨C,?_⟩
    filter_upwards [hC] with n est e through x _ _ q d _ hd
    rw [hd, profile, show clip 0 n = 0 by simp [clip], zero, add_sub_cancel_right]
    exact est e (through.mono sub)

end

/-! ## Ordinary readings -/

open Readings
local notation "soon" => 𝓝[>] (0 : ℝ)

variable {f : Firmware} {scr : Script} {w : Workspace} {d : Dials}

lemma typical_output (p : Path f scr d)
    (zero : p.W 0 = 0)
    {tr : Trace} (ends : tr.Ends)
    (air : ∃ B, ∀ᶠ t in soon, tr.FlightAt d.T p.τ p.U p.W 0 B t)
    (u : UnitsChange) {i y}
    (reads : (u.trace tr).ReadsY i y) :
    TypicalLaw f scr d y := by
  obtain ⟨B, flight⟩ := air
  let q := { p with τ := u.clock p.τ, twin := u.twin p.twin }
  have zero' : q.W 0 = 0 := zero
  have ok : ∀ᶠ t in soon, q.Air B 0 (u.trace tr) t :=
    (eventually_all.mpr (fun j => (u.soon_mul j).eventually flight)).mono
      (fun _ h => u.flightAt h)
  obtain ⟨C, estimate⟩ := q.transit B
  refine Playback.typicalLaw p.fw p.allow p.valid (Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩)
  filter_upwards [Playback.eventually_sooner ok, estimate, reads, coarse_pos]
    with s good hs ymem pos
  have h := (hs 0 _ (u.ends ends) good i _ ymem).2
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg pos.le]
  simpa [clip, Z, zero'] using h

variable [LensAPI] [Lor.PathTheory] [Lor.GeoCore] [CurvatureAPI] [ExitAPI]
variable {p : Emitter.Profile} {B H : Set w.N} {gi ge : Met} {F : Sky w.N}

local notation "M" => B ∩ w.P

section

variable {target} {γ : Bool → ℝ → Tangent w.N}
  {U W : ℕ → ℝ}
  (m : ∀ i, Mission w p B H gi ge target (F.listen B) U W (fun _ k => k = 0) (γ i))

include m

local notation "times" => (fun i => w.emitTime (γ i))

lemma flights (hp : 0 < p.P) (sub : H ⊆ w.P) {L}
    (listen : Listens w.g M H B F L) :
    let tr := L.trace w.h M B γ
    ((∀ i, ∀ᶠ t in soon, L.Read w.h M B (γ i (-t))) ∧ tr.Ends) ∧
      ∃ C, ∀ᶠ t in soon, tr.FlightAt p.P times U W 0 C t := by
  have facts (i) :
      Tendsto (fun t => L.gap w.h B (γ i (-t)).base) soon (𝓝 0) ∧
      ∀ᶠ k in atTop, ∃ C > 0, ∀ᶠ t in soon, Paid w B p.P k C (γ i) t L := by
    have h := m i
    rcases listen with ⟨θ, rfl⟩ | ⟨_, _, obs, hit, rfl⟩
    · refine ⟨h.use.gap_limit θ, Eventually.of_forall (fun k => ?_)⟩
      obtain ⟨C, hc, ready⟩ := ExitAPI.sky h.shape h.pre h.use p.P k
      exact ⟨C, hc, ready.mono (fun _ r => r θ)⟩
    · exact ExitAPI.observer h.shape h.pre h.use hp obs hit (sub hit)
  have both := Mission.family m (fun _ : Unit => L) (fun _ => 0) (fun _ => rfl)
  simp only [forall_const] at both
  obtain ⟨read, fly⟩ := both (fun i => (facts i).2)
  exact ⟨⟨fun i => read.mono (fun _ r => r i), fun i => (facts i).1⟩, fly⟩

end

/-! ## A single workspace -/

lemma launch [FlatAJ]
    {data} (r : w.Ready ∞ data gi F) (pre : w.Pre B)
    (sw : ∀ x ∈ w.I ∩ w.E, w.ec ∘ w.ic.symm =ᶠ[𝓝 (w.ic x)] switch)
    (em : BoxMatch w.g w.ec w.ann ge)
    (full : eCoords ⊆ w.ann)
    (disk : p.D = World.disk)
    (aj : AJInputs f scr p d.i gi)
    (fw : f.Valid) (allow : f.Allows scr) (valid : d.Valid f)
    (decay : p.d = f.d)
    (stride : d.T = p.P)
    {U W} (gain : d.Gains scr U W)
    (zero : U 0 = 0) (zero' : W 0 = 0)
    {z : Bichar.Phase} (beacon : Beacon gi ge p.P p.x {z.1})
    (calm : Calm ge p.P)
    (price : BlockCost ge p.P z U) :
    ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      (∀ i, w.Chip p M true i (a i) (γ i)) ∧
      TrackerPair w p M γ ∧
      ∀ H S Hstar, CausalFacts ∞ false w.g M w.σ w.P H S Hstar w.h B w.D F a γ →
        ConclusionC f scr w.g M H w.h B F (a false) γ := by
  have hp : 0 < p.P := stride ▸ valid.T_pos
  have hf := r.toFrame
  have sky : F.Pre w.g w.h M B w.P w.D := {
    ok := r.sky
    reg := r.regular
    eq := rfl
    sub := subset_closure.trans pre.closure_subset
    nhds := fun _ hx => (eventually_nhdsWithin_iff.mp (pre.nhds_W hx)).mono
      fun _ h hy => h (r.DW hy)
    past := fun _ _ c => pre.pastSet (c.mono r.DW) }
  have openM : IsOpen M := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [r.sky.isOpen.mem_nhds hx.2, sky.nhds x hx.1]
      with y hy hg using ⟨hg (r.PD hy), hy⟩
  obtain ⟨a, γ, chip, jacobi, trackers, red⟩ :=
    aj w M hf openM inter_subset_right
      (subset_inter pre.i_subset r.i_subset) r.i_match (FlatAJ.exit r.toGood pre r.sky)
  have tr := trackers 1 zero_lt_one
  rw [pair_one] at tr
  refine ⟨a, γ, chip, tr, ?_⟩
  intro H S Hstar facts
  have missions (i) :
      Mission w p B H gi ge (fun θ => F.e (F.cut B θ, θ)) (F.listen B)
        U W (fun _ k => k = 0) (γ i) :=
    { shape := hf
      pre := pre
      i_box := r.i_match
      e_box := fun _ hx => em.mat (r.ebox.mapsTo hx.1)
      sw := sw
      disk := disk
      eng := ⟨_, red.engine⟩
      tr := tr.tracker i
      use := ExitAPI.settings hf sky facts.sky (facts.emitters i)
        (facts.signals i) (facts.arrivals i)
      rates := rates hf pre r.i_match.boxMatch em full hp beacon price (zero'.trans zero.symm)
      calm := calm }
  have sub : H ⊆ w.P := facts.full.frontier_eq ▸ inter_subset_left
  refine ⟨jacobi, (missions false).use.lens.covers,
    fun _ listen => (flights missions hp sub listen).1, d, valid.timed,
    Playback.baselineLaw fw allow valid, ?_⟩
  intro L listen u i y reads
  let path : Path f scr d :=
    ⟨U, W, fun j => w.emitTime (γ j), fw, allow, valid, gain, decay ▸ tr.twin⟩
  obtain ⟨⟨-,ends⟩,air⟩ := flights missions hp sub listen
  exact typical_output path zero' ends (stride.symm ▸ air) u reads

end Single

/-! ## Run -/

open Set Filter World Flight EGain Merger EngineConfig
open scoped Assembly.Merger

section
variable [BaseStation] [EngineConfig] [Era] [Stride]

/-- Here the angular fields and their rates are dummy;
we're in the case without generator readings. -/
def single : Dials where
  cal := Era.cal
  T := Stride.T
  chi := fw.d / 2
  beta := fw.d / 4
  slow := fw.d / 8
  iModel := BaseStation.i
  eModel := BaseStation.e
  graph := 0
  src := 0
  sink := 0

variable [BaseOK] [ConfigValid] [Era.Valid]

lemma valid_single : single.Valid fw := by
  have pos := ConfigValid.valid.d_pos
  refine ⟨⟨Era.Valid.period, Era.Valid.b, Era.Valid.slip, Era.runs⟩, Stride.T_pos, ?_, ?_, ?_, ?_⟩ <;>
    simp only [single] <;> linarith only [pos]

end

public theorem makeWinsC
    [BaseStation] [EngineConfig] [Era] [Stride]
    [BaseOK] [ConfigValid] [Era.Valid]
    [Run] [IField] [EField] [EmitterStart] [Worlds] [Skies]
    [Target] [ECore] [BiGauge]
    [EBase] [ITracks] [ETracks] [BlockPinLaw]
    [OutdoorC] [SwitchMap] [Crease.OuterWalls] [Crease.Beacons]
    [Emitter.AJGO] [Issue] [Emitter.Ready]
    [Lor.PathTheory] [Lor.GeoCore] [CurvatureAPI] [LensAPI] [ExitAPI] [ShortAPI] [FlatAJ] :
    WinsC where
  ok := by
    obtain ⟨z,eq,uniq,h⟩ := BlockPinLaw.pin
    have src : Crease.PinData.pin = z.1 := eq
    filter_upwards [OutdoorC.ready, SwitchMap.ok, Crease.OuterWalls.walls,
        Crease.Beacons.beacon, Emitter.AJGO.success,
        Stamp.tame EBase.sliced, h]
      with n r sw walls beacon aj tame pin
    dsimp only at walls ⊢
    intro B pre
    obtain ⟨U, price, zero, diff⟩ := tame.one_pole uniq pin
    let W (i : ℕ) := i * (single.chi * single.T)
    have gains : single.Gains script U W := by
      have step (i) : W (i+1) - W i = single.chi * single.T := by
        simp only [W,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
      refine ⟨⟨Stride.reps, ?_, diff⟩, ?_⟩
      · exact congrArg (fun p : ℝ => Stride.reps * p) Era.Valid.aligned
      · simp only [step]
        exact tendsto_const_nhds
    rw [src] at beacon
    exact Single.launch (d := single) r pre sw walls.2 walls.1.ann.symm.subset rfl aj
      ConfigValid.valid
      ConfigValid.allows valid_single Emitter.Ready.d_eq rfl gains zero (by simp [W])
      beacon ⟨_,_,tame⟩ price

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Obs.makeWinsC

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
