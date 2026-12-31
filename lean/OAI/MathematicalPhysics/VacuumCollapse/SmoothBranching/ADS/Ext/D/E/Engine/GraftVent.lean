module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw

/-!
# Wiring up an axial solver

For ADS axial reduction, see also F D. Data and certification tests
for solving the vacuum oscillator and doing optical averaging. We give

* a specific design (`Rig`): WKB operators calibrated by windows,
  optical device with separated multiplier tested by microscope,
  over an oracle;
* multiple grammars in such a design: we can vary the scalar spaces and
  also the angular factors, proving a solve good in several ways;
* comparison tests: symmetry, layering.

Used by `VentTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Design -/

/-- Optical device and microscope, separating spacetime multiplier (`per`)
from angular factor. -/
structure Beacon (i : Type) where
  scope : Lucid.Scope i
  zone : Avg.Port
  per : Clock i → K4 → KC
  factor : OH
  χ : OH

namespace Beacon

variable {i : Type} (b : Beacon i)

/-- Full multiplier. -/
def R (k : Clock i) : OH := fun z => b.factor z * b.per k z.1

variable [Finite i]

def device : Avg.Device i :=
  Lucid.Scope.device b.R b.χ 0

def guard (Ω : Avg.Port) : Avg.Guard i :=
  b.scope.guardOn b.zone Ω

/-- Microscope criterion at metric `g`. -/
abbrev Ready (Ω : Avg.Port) (w ε : ℝ) (g : MF) : Prop :=
  b.scope.Ready b.zone Ω b.R b.χ 0 (Score.Q g) w ε

end Beacon

/-- Core solver design. Only the oracle depends on the sky. -/
structure Rig (i : Type) where
  oracle : Oracle
  cap : ℕ
  dock : Dock i
  beacon : Beacon i
  cost : ℝ
  gain : ℝ

namespace Rig

variable {i : Type} [Finite i] (r : Rig i)

def furnace (t : Ret) : Furnace i where
  oracle := r.oracle
  ops _ := r.dock.ops t
  dev _ := r.beacon.device
  cap := r.cap

def hearth (A : Ether) (P : Space (Site i)) : Hearth i where
  space := P
  ether := A
  plan _ := r.dock.plan
  wt _ := r.dock.plan.wt r.cost
  guard _ := r.beacon.guard r.oracle.Ω
  gain := r.gain

/-- Independent of retention. -/
def finish (l : Load) : (Air → MF) → (Air → MP i) → Output i :=
  (r.furnace .full).finish l

def solve (t : Ret) : Load → Fuel i → Output i :=
  (r.furnace t).solve

/-- Setup checks for optics. -/
structure Warm : Prop where
  valid : r.oracle.Valid
  cap : 1 ≤ r.cap
  gain : 0 < r.gain
  le : r.gain ≤ r.oracle.w
  per : Clock.LiftsSeq r.beacon.per
  ready {a g} : r.oracle.Ready .bare a g →
    r.beacon.Ready r.oracle.Ω r.oracle.w r.gain g

/-- Also for the vacuum solve. -/
structure Sound : Prop extends r.Warm where
  safe : r.dock.Safe
  solid : r.dock.Solid Set.univ r.cost r.gain
  cost : 300 * r.cost ≤ r.oracle.w
  lambda : r.oracle.Λ ∈ r.dock.plan.Λ
  background {a g} : r.oracle.Ready .bare a g → r.dock.plan.Background g

end Rig

/-! ## Grammars -/

namespace Ether

/-- Closure on angular factors. -/
structure Fluid (A : Ether) : Prop where
  one : A 1
  momentum (j : Fin 4) : A (fun _ z => (z.2 j : K))
  mul {c d} : A c → A d → A (c * d)
  dx {c} : A c → ∀ j, A (fun a z => OpticK.dx (c a) z j)
  dp {c} : A c → ∀ j, A (fun a z => OpticK.dp (c a) z j)
  width : ∃ v, ∀ c, A c → UniformZ v (Function.uncurry c)

def Covers (A : Ether) (Ω : Avg.Port) (w : ℝ) : Prop :=
  ∀ c, A c → ∀ a, ∀ z ∈ Ω, Hol (c a) (disc w z)

end Ether

variable {i : Type}

namespace Site

/-- Spacetime derivative. -/
def dx (j : Fin 4) (f : Site i → KC) : Site i → KC :=
  fun (a, θ, x) => difZ (fun x => f (a, θ, x)) x (Pi.single j 1)

end Site

namespace Space

def Translating (P : Space (Site i)) : Prop :=
  ∃ v, ∀ ⦃f⦄, P f → ∀ h : K4, Price v h →
    P (fun (a, θ, x) => f (a, θ, x + h))

/-- Space contains cues and admits moves. -/
structure Heard (P : Space (Site i)) (C : Track Air) : Prop where
  signal {c} : c ∈ C.cue → P (fun z => c z.1 z.2.2)
  echo {E f} : E ∈ C.move → P f → P (fun (a, θ, x) => E a (fun y => f (a, θ, y)) x)

end Space

variable [Finite i]

namespace Beacon

variable (b : Beacon i)

/-- Angular compatibility and probe clearance. -/
structure Clear (Ω : Avg.Port) (A : Ether) : Prop where
  cutoff : A (fun _ => b.χ)
  factor : A (fun _ => b.factor)
  arc {k z p} : b.scope.Hit Ω k z → p ∈ b.scope.test k z → p.Valid Ω z →
    ∀ c, A c → ∀ a, Arc (fun t => c a (p.γ t))

/-- Scalar microscope tests. -/
structure Reads (Ω : Avg.Port) (P : Space (Site i)) : Prop where
  pass {f} : P f → ∀ a, b.scope.Pass Ω (fun k z => Clock.mode (fun s => f (a, s)) k z.1)
  paint {f} : P f → P (fun z => Lucid.Scope.paint b.per (fun s => f (z.1, s)) z.2)

end Beacon

namespace Rig

variable (r : Rig i)

/-- Tests for optical averaging in a grammar. -/
structure Room (l : Load) (A : Ether) (P : Space (Site i)) : Prop where
  fluid : A.Fluid
  covers : A.Covers r.oracle.Ω r.oracle.w
  ether : r.oracle.ether l ≤ A
  ether_bare : r.oracle.ether .bare ≤ A
  full : P.Full r.oracle.w
  translate : P.Translating
  dx {f} : P f → ∀ j, P (Site.dx j f)
  heard : P.Heard (r.oracle.cue l)
  heard_bare : P.Heard (r.oracle.cue .bare)
  periodic {f} : P f → ∀ a, Clock.Periodic (fun s => f (a, s))
  mean {f} : P f → P (fun z => Clock.mean (fun s => f (z.1, s)) z.2.2)
  clear : r.beacon.Clear r.oracle.Ω A
  reads : r.beacon.Reads r.oracle.Ω P

/-- Also for solving vacuum. -/
structure Place (l : Load) (A : Ether) (P : Space (Site i)) (t : Ret) :
    Prop extends r.Room l A P where
  fine {f} : P f → ∀ a, r.dock.plan.Fine (Clock.osc (fun s => f (a, s)))
  C {f} : P.Matrix f →
    P.Matrix (fun z => (r.dock.ops t).C (Clock.osc (fun s => f (z.1, s))) z.2)
  T {f} : P.Matrix f →
    P.Matrix (fun z => (r.dock.ops t).T (Clock.osc (fun s => f (z.1, s))) z.2)

variable {r} {l : Load} {A : Ether} {P : Space (Site i)} {t : Ret}

theorem Room.bare (h : r.Room l A P) : r.Room .bare A P :=
  { h with ether := h.ether_bare, heard := h.heard_bare }

theorem Place.bare (h : r.Place l A P t) : r.Place .bare A P t :=
  { h with toRoom := h.toRoom.bare }

end Rig

/-! ## Symmetry

All the data are in **one** solver invocation or two invocations of the
same design, on the same load. The symmetry can change the sky, translate
the clock and transform spacetime and phases.
-/

open Rotate

/-- Active clock shift. -/
def Shift (h θ θ' : Clock i) : Prop := θ' = θ + h

/-- Transform of oracle answers. -/
def Oracle.Matches (r : Oracle) (l : Load) (a a' : Air)
    (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) : Prop :=
  ∀ g g', r.Ready l a g → r.Ready l a' g' → FieldMatch φ U g g' →
    FieldMatch φ U (r.serve l a g) (r.serve l a' g') ∧
    PhaseMatch φ Y c 2 (r.light l a g) (r.light l a' g')

/-- Microscope matching: check multipliers where both see the mode. -/
structure Beacon.Link (b : Beacon i) (Ω : Avg.Port) (φ : Map) (Y : Avg.Port)
    (c : K) : Prop where
  χ ⦃z⦄ : z ∈ Y → b.χ (φ.lift c z) = φ.scalar (b.χ z)
  ratio ⦃k k' z⦄ : k' = (bif φ.star then -k else k) → z ∈ Y →
    b.scope.Hit Ω k z → b.scope.Hit Ω k' (φ.lift c z) →
    b.R k' (φ.lift c z) = c⁻¹ • φ.scalar (b.R k z)

/-- Output comparison at two skies. -/
structure Output.Match (o o' : Output i) (a a' : Air)
    (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) (h : Clock i) : Prop where
  y : ProfileMatch φ U (Shift h) (o.y a) (o'.y a')
  F : ProfileMatch φ U (Shift h) (o.F a) (o'.F a')
  eff : FieldMatch φ U (o.eff a) (o'.eff a')
  H : WaveMatch φ Y c (Shift h) 2 (o.H a) (o'.H a')
  J : PhaseMatch φ Y c 2 (o.J a) (o'.J a')
  G (ℓ) : WaveMatch φ Y c (Shift h) 1 (o.G ℓ a) (o'.G ℓ a')
  V (ℓ) : PhaseMatch φ Y c 2 (o.V ℓ a) (o'.V ℓ a')

namespace Rig

variable (r : Rig i)

/-- Symmetry test after the vacuum solve. -/
structure Servo (l : Load) (a a' : Air) (φ : Map) (U : Set K4) (Y : Avg.Port)
    (c : K) : Prop where
  phase : PhaseDomain φ Y c r.oracle.Ω r.oracle.Ω
  view : Set.MapsTo Prod.fst Y U
  oracle : r.oracle.Matches l a a' φ U Y c
  link : r.beacon.Link r.oracle.Ω φ Y c

/-- Grammar membership for the matrix family argument. -/
def Carries (P : Space (Site i)) (y : Air → MP i) : Prop :=
  P.Matrix (fun z => y z.1 z.2)

/-- Preservation of matching at the vacuum operators on all sane inputs. -/
abbrev OpsLink (t : Ret) (φ : Map) (U : Set K4) (h : Clock i) : Prop :=
  OpsMatch φ U (Shift h) r.dock.plan.zone r.dock.plan.zone
    (r.dock.ops t) (r.dock.ops t)

/-- Weaker test just on inputs in two grammars at specified skies. -/
structure OpsCheck (P P' : Space (Site i)) (t : Ret) (a a' : Air)
    (φ : Map) (U : Set K4) (h : Clock i) : Prop where
  C {y y'} : Carries P y → Carries P' y' →
    r.dock.plan.zone.saneY (y a) → r.dock.plan.zone.saneY (y' a') →
    ProfileMatch φ U (Shift h) (y a) (y' a') →
    ProfileMatch φ U (Shift h) ((r.dock.ops t).C (y a)) ((r.dock.ops t).C (y' a'))
  T {f f'} : Carries P f → Carries P' f' →
    r.dock.plan.zone.saneF (f a) → r.dock.plan.zone.saneF (f' a') →
    ProfileMatch φ U (Shift h) (f a) (f' a') →
    ProfileMatch φ U (Shift h) ((r.dock.ops t).T (f a)) ((r.dock.ops t).T (f' a'))

theorem check_of_opsLink {r : Rig i} {P P' t a a' φ U h}
    (H : r.OpsLink t φ U h) : r.OpsCheck P P' t a a' φ U h :=
  ⟨fun _ _ => H.C, fun _ _ => H.T⟩

end Rig

/-! ## Layering -/

open Score (World Pilot Receipt)
open Raw (PriceOn Above)

/-- One step at a sky realized by an output. -/
structure Output.Realizes (o : Output i) (a : Air) (W : World) (u : Receipt i)
    (g : MF) : Prop where
  vac : u.Vac W g (o.y a) (Clock.osc (o.F a))
  claim : u.Claim W (o.pass a) (o.H a) (o.J a)
  opt : u.Opt W g (o.H a) (o.J a)

namespace Rig

variable (r : Rig i)

/-- We can vary the receipt by a filter on oscillatory densities.
For instance, by pinning one such density we only need to check
recovery there. -/
def pilot (t : Ret) (filter : MP i → Prop) : Pilot i where
  ops := r.dock.ops t
  device := r.beacon.device
  zone := { r.dock.plan.zone with gw := fun g => ∃ a, r.oracle.Ready .bare a g }
  wt := r.dock.plan.wt r.cost
  strict f := r.dock.plan.FineM f ∧ filter f
  guard := r.beacon.guard

def receipt (t : Ret) (s : MP i) (filter : MP i → Prop) : Receipt i where
  pilot := r.pilot t filter
  seed := s
  allow s' := s' = s

/-- The solve scale covers the world settings. -/
structure Covers (W : World) : Prop where
  ok : W.OK
  lambda : r.oracle.Λ = W.Λ
  cost : r.oracle.w ≤ W.w
  port : W.Ω ⊆ r.oracle.Ω

/-- Microscope criterion also holds in a specified world. -/
def Glass (W : World) : Prop :=
  ∀ ⦃a g⦄, r.oracle.Ready .bare a g → r.beacon.Ready W.Ω W.w r.gain g

/-- Slacks for realizing an output (assuming price `p` of the metric
oscillation). The rate `s` buys precision per degree. -/
structure Threshold (l : Load) (W : World) (p s : ℝ) : Prop where
  toggle : l = .bare ∨ p ≤ min (r.oracle.cost l)
    (min (r.oracle.cost l.prev) (r.oracle.cost l.prev.prev))
  nonneg : 0 ≤ s
  room : W.r + s + 10^5 * r.oracle.w ≤ p
  coverage : W.e ≤ s * (r.cap + 1)

/-- Comparing the vacuum step of this design with a possibly more specific
one: sane inclusion and agreement of the two operators on the comparison
region. `U` can of course be the whole space. -/
structure Extension (t : Ret) (U : Set K4) (v : Pilot i) : Prop where
  y {y} : v.zone.saneY y →
    r.dock.plan.zone.saneY y ∧
      Set.EqOn ((r.dock.ops t).C y) (v.ops.C y) (Prod.snd ⁻¹' U)
  f {f} : v.zone.saneF f → v.strict f →
    r.dock.plan.zone.saneF f ∧
      Set.EqOn ((r.dock.ops t).T f) (v.ops.T f) (Prod.snd ⁻¹' U)

/-! ### Basic layering criteria

These use *no* grammar.
-/

variable {r} {t : Ret} {W : World} {U : Set K4}
variable {filter : MP i → Prop} {s : MP i}

theorem shrinks : (r.pilot t filter).Shrinks :=
  fun _ _ h _ h' => Lucid.Scope.admit_mono h' h

omit [Finite i] in
theorem Covers.weaken (h : r.Covers W) {V} (k : W.Refines V) (ok : V.OK) : r.Covers V :=
  ⟨ok, h.lambda.trans k.lambda, h.cost.trans k.w, k.sub.trans h.port⟩

theorem Warm.pilot_lit [Lucid.ScopeTheory] (hr : r.Warm)
    (hg : r.Glass W) : (r.pilot t filter).Lit W := by
  intro g h _ _
  obtain ⟨_, h⟩ := h
  exact ⟨_, hr.gain, Lucid.ScopeTheory.secures (hg h)⟩

namespace Sound

variable (hr : r.Sound) (hw : r.Covers W)
include hr hw

theorem firm [Axis.Theory] [GraftTheory]
    (hs : r.dock.Solid U r.cost r.gain) :
    (r.pilot t filter).Firm W U := by
  have e := (hr.safe.contractsOn (hr.safe.stable hs) t _ hr.lambda).weaken
    (hr.cost.trans hw.cost) le_rfl hr.gain
  refine ⟨r.gain, r.dock.plan.wtOn U (r.dock.plan.above U) r.cost, ?_⟩
  rw [← hw.lambda]
  exact { e with
    linear := { e.linear with }
    sane := fun ⟨_, h⟩ => e.sane (hr.background h)
    contract := fun ⟨_, h⟩ => e.contract (hr.background h) }

variable [Axis.Theory]

theorem clean_tested
    (h : ∀ f, r.dock.plan.FineM f → filter f → r.dock.plan.Tested U r.cost f W.e) :
    (r.receipt t s filter).Clean W U := by
  intro g y f p hv hp hd
  change (r.receipt t s filter).Vac W g y f at hv
  obtain ⟨_, bg⟩ := hv.gw
  obtain ⟨_, hb⟩ := hv.bound
  exact (hr.safe.calibrated.recover_tested (hr.background bg) hv.strict.1 hv.symm_B
    ⟨_, Raw.priceOn_of_price hb⟩
    (Axis.Plan.Checked.mono (h _ hv.strict.1 hv.strict.2) fun _ _ _ h => h.mono hp)
    hd).mono (sub_le_sub_left (hr.cost.trans hw.cost) p)

theorem clean_pale
    (h : ∀ f, r.dock.plan.FineM f → filter f → r.dock.plan.Pale U r.cost s f W.e) :
    (r.receipt .full s filter).Clean W U := by
  intro g y f p hv hp hd
  change (r.receipt .full s filter).Vac W g y f at hv
  obtain ⟨_, bg⟩ := hv.gw
  obtain ⟨_, hb⟩ := hv.bound
  obtain ⟨s', hs, fp⟩ := hv.fp
  change y = s' + (r.dock.ops .full).C y - (r.dock.ops .full).T f at fp
  rw [show s' = s from hs.allow, hr.safe.ops_full] at fp
  exact (hr.safe.calibrated.recover_pale (hr.background bg)
    hv.saneY.1.fineM_basic hv.strict.1 hv.saneY.2 hv.symm_B ⟨_, Raw.priceOn_of_price hb⟩
    fp ((h _ hv.strict.1 hv.strict.2).mono hp) hd).mono (sub_le_sub_left (hr.cost.trans hw.cost) p)

variable [GraftTheory] [RawTheory]

theorem vacMatch {v : Receipt i}
    (hs : r.dock.Solid U r.cost r.gain) (hu : W.Wide U)
    (hv : r.Extension t U v.pilot) (h : Above U W.e (s - v.seed)) :
    (r.receipt t s filter).VacMatch v W U := by
  apply Receipt.vacMatch_of_pays hw.ok hu (hr.firm hw hs)
  intro g y f ha
  have ey := hv.y ha.saneY
  have ef := hv.f ha.saneF ha.strict
  refine ⟨ey.1, ef.1, ?_⟩
  change Above U W.e (y - (s + (r.dock.ops t).C y - (r.dock.ops t).T f))
  apply (ha.pays (U := U)).price.sub_trans
  intro z hz
  simpa only [Pi.sub_apply, Pi.add_apply, ey.2 hz, ef.2 hz,
    sub_sub_sub_cancel_right, add_sub_add_right_eq_sub] using h.sub_symm z hz

variable [Lucid.ScopeTheory] [Avg.PassageTheory]

theorem matchReceipts {s' filter'}
    (hs : r.dock.Solid U r.cost r.gain) (hg : r.Glass W)
    (hu : W.Wide U) (hv : W.Views U) (h : Above U W.e (s - s')) :
    (r.receipt t s filter).Match (r.receipt t s' filter') W U :=
  ⟨hr.vacMatch hw hs hu ⟨fun hy => ⟨hy, fun _ _ => rfl⟩, fun hf _ => ⟨hf, fun _ _ => rfl⟩⟩ h,
    Receipt.optMatch_of_switch hw.ok hv (hr.toWarm.pilot_lit hg) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ ha => ha)⟩

end Sound

theorem extension_of_sector [Axis.Theory] {r' : Rig i}
    (hs : Dock.Sector r'.dock r.dock) (h : r'.dock.Safe) :
    r.Extension t U (r'.pilot t filter) :=
  ⟨fun hy => ⟨hs.saneY hy, fun _ _ => congrFun (hs.ops_C h t hy.1.fineM_basic) _⟩,
    fun hf _ => ⟨hs.basic hf, fun _ _ => congrFun (hs.ops_T h t hf) _⟩⟩

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
