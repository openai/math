module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncTrio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFLin

/-!
# Single-site ingredients for truncation

Interface `SingleTheory` for the reflecting proof (ADS, station mechanics).

* Flat self-action and its gradient.
* Moment fields (through dipole order) and backreaction by moment operators.
* Detuning.
* Ward identities.

We include width, covariance, price, and joint lift / arc statements.
Width retention of the self-interaction uses a shrinking argument on a
singleton station.

Conventions / usage:

* `open SingleTheory`. E.g. `trios.pair_arc`, `moments.fits`, `bends.grad`,
  `wards.af_dil`. Also some wrappers `afG.tight` etc.
* The site hypotheses distinguish width control (`Tight` / `Fits`) in a
  fixed geometry (`Firm` / `Housed`), and merely lying in such a class
  (`Cased`). Many coarse results and algebraic laws only require `Plain`
  (no geometry or inversion symmetry).
* The pairing `budPair` uses twice the real part and occupation weights.
  Although it can be degenerate, the (divided) gradient formulas themselves
  use polynomial expressions down to zero occupation.
* `afLog` and `afG` are respectively at given log scale and scale one.
  `afAction` is also at scale one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Conditions -/

namespace Canopy

/-- Valid at width p; extended rows allowed only at a primary. -/
structure Firm (C : Canopy) (ext : Bool) (p : ℝ) : Prop where
  tier : Tier p
  valid : ∃ primary : Bool, C.Valid primary p ∧ ext ≤ primary

/-- Valid at full width; fits with the satellite dropped at width p. -/
structure Housed (C : Canopy) (ext : Bool) (p : ℝ) : Prop where
  tier : Tier p
  firm : C.Firm ext 1.1
  drop : C.drop.Fits p

end Canopy

/-- Fits tightly in some valid canopy. -/
def Sheaf.Cased (X : Sheaf) : Prop :=
  ∃ C ext, C.Firm ext 1.1 ∧ X.Tight C ext 1.1

section
variable {C : Canopy} {ext prim : Bool} {p q : ℝ} {X : Sheaf}

namespace Canopy

theorem Valid.firm (h : C.Valid prim p) (ht : Tier p) (he : ext ≤ prim) : C.Firm ext p :=
  ⟨ht, _, h, he⟩

namespace Firm

variable (h : C.Firm ext p)
include h

theorem ready : C.Ready ext p :=
  have ⟨_, hv, he⟩ := h.valid
  hv.ready h.tier he

theorem fits : C.Fits p := h.ready.fits

theorem wide (ht : Tier q) (hf : C.Fits q) : C.Firm ext q :=
  have ⟨_, hv, he⟩ := h.valid
  Valid.firm { hv with fits := hf } ht he

theorem top : C.Firm ext 1.1 :=
  h.wide ⟨by norm_num, le_rfl⟩ (h.fits.mono h.tier.2)

theorem rotate (r : KS3) : (C.rotate r).Firm ext p :=
  have ⟨_, hv, he⟩ := h.valid
  (hv.rotate r).firm h.tier he

theorem drop : C.drop.Firm ext p :=
  have ⟨_, hv, he⟩ := h.valid
  hv.drop.firm h.tier he

theorem housed : C.Housed ext p := ⟨h.tier, h.top, h.fits.drop⟩

end Firm

namespace Housed

variable (h : C.Housed ext p)
include h

theorem buffered : C.Buffered ext p := ⟨h.tier, h.firm.ready.base, h.firm.fits, h.drop⟩

theorem wide (ht : Tier q) (hf : C.Fits q) : C.Firm ext q :=
  h.firm.wide ht hf

theorem firmDrop : C.drop.Firm ext p :=
  h.firm.drop.wide h.tier h.drop

theorem rotate (r : KS3) : (C.rotate r).Housed ext p :=
  ⟨h.tier, h.firm.rotate r, h.drop.rotate r⟩

end Housed
end Canopy

theorem DeckOK.housed (h : DeckOK C prim p) (he : ext ≤ prim) : C.Housed ext p :=
  ⟨h.tier, h.valid.firm ⟨by norm_num, le_rfl⟩ he, h.drop⟩

theorem Sheaf.Tight.cased [FitTheory] (hx : X.Tight C ext p) (hc : C.Firm ext p) : X.Cased :=
  ⟨_, _, hc.top, hx.mono hc.tier.2⟩

theorem Sheaf.Fits.cased (hx : X.Fits C ext p) (hc : C.Housed ext p) : X.Cased :=
  ⟨_, _, hc.firm, (hx.mono hc.tier.2).tight hc.firm.fits⟩

theorem Sheaf.Cased.plain [FitTheory] (hx : X.Cased) : X.Plain :=
  have ⟨_, _, hc, ht⟩ := hx
  ht.plain hc.ready

end

/-! ## Mixed self-term -/

/-- The cubic gradient expression, polarized before symmetrizing all three slots.
On plain inputs, symmetric in the first two; antilinear in the last one. -/
def afTri (L lam : K) (X Y Z : Sheaf) : Sheaf :=
  fun w z => ∫ᶻ u, (∫ᶻ v, lam ^ afGap w u v • Pack.af L (X u) (Y v) (Z (u + v - w)) z ∂gridZ)
    ∂gridZ

theorem afTri_diag (L lam : K) (X : Sheaf) :
    afTri L lam X X X = afLog L lam X := rfl

/-- Real quartic expression, with the twice-real pairing. -/
def afQuart (L lam : K) (X Y Z W : Sheaf) : K :=
  budPair lam (afTri L lam X Y Z) W

theorem afAction_eq (lam : K) (X : Sheaf) :
    afAction lam X = afQuart 0 lam X X X X / 4 := rfl

namespace Single

/-- Loss allowance in single-site price estimates. -/
abbrev fee : ℝ := 10 ^ 20

/-! ## Through fields -/

/-- Calculus and rotation of moment fields. -/
structure Fields : Prop where
  pair_price {p q : ℝ} {Y Z : Trio} (hy : Lifts Y) (hz : Lifts Z)
      (py : Price p Y) (pz : Price q Z) :
    Price (p + q) (Y.pair Z)
  pair_arc {Y Z : K → Trio} (hy : ∀ t ∈ delta, Lifts (Y t)) (hz : ∀ t ∈ delta, Lifts (Z t))
      (ay : Arc Y) (az : Arc Z) :
    Arc (fun t => (Y t).pair (Z t))
  pair_joint {P R : Type} [Reps P R] {U : Set P} {Y Z : P → Trio}
      (hy : Trio.Joint Y U) (hz : Trio.Joint Z U) :
    LiftsOn (fun t => (Y t).pair (Z t)) U
  pair_dif {p : ℝ} {Y Z : K → Trio} (hp : 0 < p)
      (hy : ∀ t ∈ delta, (Y t).Good p) (hz : ∀ t ∈ delta, (Z t).Good p)
      (ay : Arc Y) (az : Arc Z) :
    HasDifZ (fun t => (Y t).pair (Z t)) 0 1
      ((difZ Y 0 1).pair (Z 0) + (Y 0).pair (difZ Z 0 1))
  solid {p : ℝ} (hp : 0 < p) : Solid (Trio.Good p)
  pair_integral {P R : Type} [Reps P R] {μ : MeasureZ P} [μ.Finite] {Y : Trio} {Z : P → Trio}
      (hy : Lifts Y) (hz : Trio.Joint Z μ.set) :
    Y.pair (Trio.integral μ Z) = ∫ᶻ t, Y.pair (Z t) ∂μ
  integral_good {P R : Type} [Reps P R] {μ : MeasureZ P} [μ.Finite] {Y : P → Trio} {p : ℝ}
      (hp : 0 < p) (hy : ∀ t ∈ μ.set, (Y t).Good p) (ly : Trio.Joint Y μ.set) :
    (Trio.integral μ Y).Good p

  act_one (Y : Trio) : Y.act 1 = Y
  act_mul (r s : KS3) (Y : Trio) : Y.act (r * s) = (Y.act s).act r
  act_add (r : KS3) (Y Z : Trio) : (Y + Z).act r = Y.act r + Z.act r
  act_smul (r : KS3) (a : K) (Y : Trio) : (a • Y).act r = a • Y.act r
  act_price {p : ℝ} (r : KS3) {Y : Trio} (py : Price p Y) :
    Price p (Y.act r)
  act_good {p : ℝ} (hp : 0 < p) (r : KS3) {Y : Trio} (hy : Y.Good p) :
    (Y.act r).Good p
  act_joint {P R : Type} [Reps P R] {U : Set P} {r : P → KS3} {Y : P → Trio}
      (hr : LiftsOn r U) (hy : Trio.Joint Y U) :
    Trio.Joint (fun t => (Y t).act (r t)) U
  act_arc {p : ℝ} {r : K → KS3} {Y : K → Trio} (hp : 0 < p)
      (hy : ∀ t ∈ delta, (Y t).Good p)
      (hr : ∀ t ∈ delta, High p ((r t).1 - (r 0).1)) (ar : Arc r) (ay : Arc Y) :
    Arc (fun t => (Y t).act (r t))
  act_dif {p : ℝ} (hp : 0 < p) (a : Fin 3 → K) {Y : Trio} (hy : Y.Good p) :
    HasDifZ (fun t : K => Y.act (KS3.exp ((t / 2) • a))) 0 1 (Y.rTurn a)
  act_pair (r : KS3) {Y Z : Trio} (hy : Lifts Y) (hz : Lifts Z) :
    (Y.act r).pair (Z.act r) = Y.pair Z

  rTurn_good {p : ℝ} (hp : 0 < p) (a : Fin 3 → K) {Y : Trio} (hy : Y.Good p) :
    (Y.rTurn a).Good p
  rTurn_price {p q r : ℝ} (hp : 0 < p) {a : Fin 3 → K} {Y : Trio} (hy : Y.Good p)
      (ha : Price q a) (py : Price r Y) :
    Price (q + r - p) (Y.rTurn a)
  rTurn_pair {p : ℝ} (hp : 0 < p) (a : Fin 3 → K) {Y Z : Trio}
      (hy : Y.Good p) (hz : Z.Good p) :
    (Y.rTurn a).pair Z = -Y.pair (Z.rTurn a)
  rTurn_joint {P R : Type} [Reps P R] {U : Set P} {a : P → Fin 3 → K} {Y : P → Trio}
      {p : ℝ} (hp : 0 < p) (hy : ∀ t ∈ U, (Y t).Good p)
      (la : LiftsOn a U) (ly : Trio.Joint Y U) :
    Trio.Joint (fun t => (Y t).rTurn (a t)) U
  rTurn_arc {a : K → Fin 3 → K} {Y : K → Trio} {p : ℝ} (hp : 0 < p)
      (hy : ∀ t ∈ delta, (Y t).Good p)
      (aa : Arc a) (ay : Arc Y) :
    Arc (fun t => (Y t).rTurn (a t))

/-! ## Elementary operators -/

/-- A linear maneuver on plain packets. -/
structure Maneuver (F : Sheaf → Sheaf) : Prop where
  tight {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) {X : Sheaf}
      (hx : X.Tight C ext p) :
    (F X).Tight C ext p
  fits {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Housed ext p) {X : Sheaf}
      (hx : X.Fits C ext p) :
    (F X).Fits C ext p
  plain {X : Sheaf} (hx : X.Plain) : (F X).Plain
  add {X Y : Sheaf} (hx : X.Plain) (hy : Y.Plain) : F (X + Y) = F X + F Y
  smul (a : K) {X : Sheaf} (hx : X.Plain) : F (a • X) = a • F X
  inflate (a : K) {X : Sheaf} (hx : X.Plain) : F (X.inflate a) = (F X).inflate a

/-- Time shift (flat, cell units) and dilation.

Both are usable in a working neighborhood of the identity, here
taken very small so even their arcs preserve tubes on our tiers. -/
structure Movement : Prop where
  shift {t : K} (ht : Price 100 t) : Maneuver (Sheaf.shift t)
  shift_price {t : K} (ht : Price 100 t) {X : Sheaf} (hx : X.Plain)
      {p : ℝ} (px : Price p X) : Price p (X.shift t)
  shift_joint {P R : Type} [Reps P R] {U : Set P} {a : P → K} {X : P → Sheaf}
      (ha : ∀ t ∈ U, Price 100 (a t))
      (hx : ∀ t ∈ U, (X t).Plain) (la : LiftsOn a U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).shift (a t)) U
  shift_arc {a : K → K} {X : K → Sheaf} (ha : ∀ t ∈ delta, Price 100 (a t))
      (hx : ∀ t ∈ delta, (X t).Plain) (aa : Arc a) (ax : Arc X) :
    Arc (fun t => (X t).shift (a t))
  shift_zero (X : Sheaf) : X.shift 0 = X
  shift_add (s t : K) (X : Sheaf) : X.shift (s + t) = (X.shift t).shift s
  shift_dif {X : Sheaf} (hx : X.Plain) :
    HasDifZ (fun t => X.shift t) 0 1 (X.rTime 0)
  shift_pair {t : K} (ht : Price 100 t) (lam : K) {X Y : Sheaf}
      (hx : X.Plain) (hy : Y.Plain) :
    budPair lam (X.shift t) (Y.shift t) = budPair lam X Y

  dil {a : K} (ha : Price 100 (a - 1)) : Maneuver (Sheaf.dil a)
  dil_price {a : K} (ha : Price 100 (a - 1)) {X : Sheaf} (hx : X.Plain)
      {p : ℝ} (px : Price p X) : Price p (X.dil a)
  dil_joint {P R : Type} [Reps P R] {U : Set P} {a : P → K} {X : P → Sheaf}
      (ha : ∀ t ∈ U, Price 100 (a t - 1))
      (hx : ∀ t ∈ U, (X t).Plain) (la : LiftsOn a U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).dil (a t)) U
  dil_arc {a : K → K} {X : K → Sheaf} (ha : ∀ t ∈ delta, Price 100 (a t - 1))
      (hx : ∀ t ∈ delta, (X t).Plain) (aa : Arc a) (ax : Arc X) :
    Arc (fun t => (X t).dil (a t))
  dil_one (X : Sheaf) : X.dil 1 = X
  dil_mul {a b : K} (ha : 0 < a) (hb : 0 < b) (X : Sheaf) :
    X.dil (a * b) = (X.dil b).dil a
  dil_dif {X : Sheaf} (hx : X.Plain) :
    HasDifZ (fun a => X.dil a) 1 1 (X.rDil + (1 / 2 : K) • X)
  dil_pair {a : K} (ha : Price 100 (a - 1)) (lam : K) {X Y : Sheaf}
      (hx : X.Plain) (hy : Y.Plain) :
    budPair lam (X.dil a) (Y.dil a) = a * budPair lam X Y

  rDil : Maneuver Sheaf.rDil
  rDil_price {X : Sheaf} (hx : X.Plain) {p : ℝ} (px : Price p X) :
    Price (p - fee) X.rDil
  rDil_joint {P R : Type} [Reps P R] {U : Set P} {X : P → Sheaf}
      (hx : ∀ t ∈ U, (X t).Plain) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).rDil) U
  rDil_arc {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    Arc (fun t => (X t).rDil)

/-- The angular and phase detuning operator. -/
structure Tunes : Prop where
  maneuver (Ω : Fin 3 → K) (ν : Word) : Maneuver (Sheaf.detune Ω ν)
  price {X : Sheaf} {Ω : Fin 3 → K} {ν : Word}
      (hx : X.Plain) {p q : ℝ} (hΩ : Price p Ω) (hν : Price p ν) (px : Price q X) :
    Price (p + q - fee) (X.detune Ω ν)
  joint {P R : Type} [Reps P R] {U : Set P} {Ω : P → Fin 3 → K} {ν : P → Word}
      {X : P → Sheaf} (hx : ∀ t ∈ U, (X t).Plain)
      (lΩ : LiftsOn Ω U) (lν : LiftsOn ν U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (X t).detune (Ω t) (ν t)) U
  arc {Ω : K → Fin 3 → K} {ν : K → Word} {X : K → Sheaf}
      (hx : ∀ t ∈ delta, (X t).Plain) (aΩ : Arc Ω) (aν : Arc ν) (ax : Arc X) :
    Arc (fun t => (X t).detune (Ω t) (ν t))
  add (Ω W : Fin 3 → K) (ν n : Word) {X : Sheaf} (hx : X.Plain) :
    X.detune (Ω + W) (ν + n) = X.detune Ω ν + X.detune W n
  smul (a : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Plain) :
    X.detune (a • Ω) (a • ν) = a • X.detune Ω ν
  pair (lam : K) (Ω : Fin 3 → K) (ν : Word) {X Y : Sheaf} (hx : X.Plain) (hy : Y.Plain) :
    budPair lam (X.detune Ω ν) Y = budPair lam X (Y.detune Ω ν)
  act (r : KS3) (α : Word) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Plain) :
    (X.act r α).detune (KS3.rotate r *ᵥ Ω) ν = (X.detune Ω ν).act r α
  shift {t : K} (ht : Price 100 t) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Plain) :
    (X.shift t).detune Ω ν = (X.detune Ω ν).shift t
  dil {a : K} (ha : Price 100 (a - 1)) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Plain) :
    (X.dil a).detune Ω ν = (X.detune Ω ν).dil a

/-! ## Moment fields -/

/-- The three moments and total mass.

At zero satellite occupation, these only see the uncharged part (for that color).
This permits width retention in the latent (`Fits`) classes. -/
structure Moments : Prop where
  mass_eq (lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam X = integralZ kProb2 (budρ lam X)
  tight {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) (lam : K) {X : Sheaf}
      (hx : X.Tight C ext p) :
    (budTrio lam X).Good p
  fits {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Housed ext p) {lam : K} (hl : lam ≠ 0 → C.Fits p)
      {X : Sheaf} (hx : X.Fits C ext p) :
    (budTrio lam X).Good p
  tangent (lam : K) {X : Sheaf} (hx : X.Plain) : (budTrio lam X).Tangent
  reg (lam : K) {X : Sheaf} (hx : X.Plain) :
    RegularZ fee (budTrio lam X) Set.univ
  zero (lam : K) : budTrio lam 0 = 0 ∧ budMass lam 0 = 0
  price {lam : K} {X : Sheaf} (hx : X.Plain) {p q : ℝ} (hp : p ≤ 0)
      (pl : Price p lam) (px : Price q X) :
    Price (2 * p + 2 * q - fee) (budTrio lam X)
  price_sub {lam lam' : K} {X X' : Sheaf} (hx : X.Plain) (hx' : X'.Plain)
      {p r : ℝ} (hp : p ≤ 0)
      (pl : Price p lam) (pl' : Price p lam') (px : Price p X) (px' : Price p X')
      (dl : Price r (lam - lam')) (dx : Price r (X - X')) :
    Price (3 * p + r - fee) (budTrio lam X - budTrio lam' X')
  arc {lam : K → K} {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain)
      (al : Arc lam) (ax : Arc X) :
    Arc (fun t => budTrio (lam t) (X t))
  joint {P R : Type} [Reps P R] {U : Set P} {lam : P → K} {X : P → Sheaf}
      (hx : ∀ t ∈ U, (X t).Plain) (ll : LiftsOn lam U) (lx : Sheaf.Joint X U) :
    Trio.Joint (fun t => budTrio (lam t) (X t)) U

  mass_price {lam : K} {X : Sheaf} (hx : X.Plain) {p q : ℝ} (hp : p ≤ 0)
      (pl : Price p lam) (px : Price q X) :
    Price (2 * p + 2 * q - fee) (budMass lam X)
  mass_arc {lam : K → K} {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain)
      (al : Arc lam) (ax : Arc X) :
    Arc (fun t => budMass (lam t) (X t))
  mass_joint {P R : Type} [Reps P R] {U : Set P} {lam : P → K} {X : P → Sheaf}
      (hx : ∀ t ∈ U, (X t).Plain) (ll : LiftsOn lam U) (lx : Sheaf.Joint X U) :
    LiftsOn (fun t => budMass (lam t) (X t)) U

  smul (a lam : K) {X : Sheaf} (hx : X.Plain) :
    budTrio lam (a • X) = a ^ 2 • budTrio lam X
  inflate (a lam : K) {X : Sheaf} (hx : X.Plain) :
    budTrio lam (X.inflate a) = budTrio (lam * a ^ 2) X
  act (r : KS3) (α : Word) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budTrio lam (X.act r α) = (budTrio lam X).act r
  shift {t : K} (ht : Price 100 t) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budTrio lam (X.shift t) = budTrio lam X + t • Trio.mk 0 (budρ lam X) 0
  dil {a : K} (ha : Price 100 (a - 1)) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budTrio lam (X.dil a) =
      Trio.mk (budρ lam X) (a • budTime lam X) (a • budImpact lam X)
  mass_smul (a lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam (a • X) = a ^ 2 * budMass lam X
  mass_inflate (a lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam (X.inflate a) = budMass (lam * a ^ 2) X
  mass_act (r : KS3) (α : Word) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam (X.act r α) = budMass lam X
  mass_shift {t : K} (ht : Price 100 t) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam (X.shift t) = budMass lam X
  mass_dil {a : K} (ha : Price 100 (a - 1)) (lam : K) {X : Sheaf} (hx : X.Plain) :
    budMass lam (X.dil a) = budMass lam X

/-- Moment coefficients acting back on the input packet.
This is the gradient of their pairing with `budTrio` (i.e., a density
interaction when only scalar coefficients are present). -/
structure Bends : Prop where
  tight {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) {Y : Trio} (hy : Y.Good p)
      {X : Sheaf} (hx : X.Tight C ext p) :
    (Y.bend X).Tight C ext p
  fits {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Housed ext p) {Y : Trio} (hy : Y.Good p)
      {X : Sheaf} (hx : X.Fits C ext p) :
    (Y.bend X).Fits C ext p
  price {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : Sheaf} (hx : X.Plain)
      {a b : ℝ} (py : Price a Y) (px : Price b X) :
    Price (a + b - max 1 (p / 10) * fee) (Y.bend X)
  arc {p : ℝ} {Y : K → Trio} {X : K → Sheaf}
      (hy : ∀ t ∈ delta, (Y t).Good p) (hx : ∀ t ∈ delta, (X t).Plain)
      (ay : Arc Y) (ax : Arc X) :
    Arc (fun t => (Y t).bend (X t))
  joint {P R : Type} [Reps P R] {U : Set P} {p : ℝ} {Y : P → Trio} {X : P → Sheaf}
      (hy : ∀ t ∈ U, (Y t).Good p) (hx : ∀ t ∈ U, (X t).Plain)
      (ly : Trio.Joint Y U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (Y t).bend (X t)) U

  scalar (f : KS2 → K) (X : Sheaf) :
    (Trio.scalar f).bend X = fun w => Pack.mADens (fun n => f n) (X w)
  zero (Y : Trio) : Y.bend 0 = 0
  add_left {p : ℝ} {Y Z : Trio} (hy : Y.Good p) (hz : Z.Good p) {X : Sheaf} (hx : X.Plain) :
    (Y + Z).bend X = Y.bend X + Z.bend X
  smul_left (a : K) {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : Sheaf} (hx : X.Plain) :
    (a • Y).bend X = a • Y.bend X
  add_right {p : ℝ} {Y : Trio} (hy : Y.Good p) {X Z : Sheaf} (hx : X.Plain) (hz : Z.Plain) :
    Y.bend (X + Z) = Y.bend X + Y.bend Z
  smul_right (a : K) {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : Sheaf} (hx : X.Plain) :
    Y.bend (a • X) = a • Y.bend X
  pair (lam : K) {p : ℝ} {Y : Trio} (hy : Y.Good p)
      {X Z : Sheaf} (hx : X.Plain) (hz : Z.Plain) :
    budPair lam (Y.bend X) Z = budPair lam X (Y.bend Z)
  pair_self (lam : K) {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : Sheaf} (hx : X.Plain) :
    budPair lam (Y.bend X) X = 2 * Y.pair (budTrio lam X)
  grad (lam : K) {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : K → Sheaf}
      (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    HasDifZ (fun t => Y.pair (budTrio lam (X t))) 0 1
      (budPair lam (Y.bend (X 0)) (difZ X 0 1))

  inflate (a : K) {p : ℝ} {Y : Trio} (hy : Y.Good p) {X : Sheaf} (hx : X.Plain) :
    Y.bend (X.inflate a) = (Y.bend X).inflate a
  act (r : KS3) (α : Word) {p : ℝ} {Y : Trio} (hy : Y.Good p)
      {X : Sheaf} (hx : X.Plain) :
    (Y.act r).bend (X.act r α) = (Y.bend X).act r α
  shift {t : K} (ht : Price 100 t) {p : ℝ} {Y : Trio} (hy : Y.Good p)
      {X : Sheaf} (hx : X.Plain) :
    Y.bend (X.shift t) = ((Y + t • Trio.scalar Y.second).bend X).shift t
  dil {a : K} (ha : Price 100 (a - 1)) {p : ℝ} {Y : Trio} (hy : Y.Good p)
      {X : Sheaf} (hx : X.Plain) :
    Y.bend (X.dil a) = ((Trio.mk (a⁻¹ • Y.first) Y.second Y.third).bend X).dil a

end Single

/-! ## Self-interaction algebra -/

section
open scoped ComplexConjugate

variable (L lam : K) (a : K) (b : KC) (X X' Y Y' Z Z' : Sheaf)

private theorem int_tri_smul (b : KC) (f : Word → Pack.Hel) :
    (∫ᶻ w, b • f w ∂gridZ) = b • integralZ gridZ f :=
  (map_integralZ gridZ f (b • (LinearMap.id : Pack.Hel →ₗ[K] Pack.Hel))).symm

theorem afTri_add_fst :
    afTri L lam (X + X') Y Z = afTri L lam X Y Z + afTri L lam X' Y Z := by
  funext w z
  simp only [afTri, Pi.add_apply, Pack.af_add_fst, smul_add, integralZ_add]

theorem afTri_add_snd :
    afTri L lam X (Y + Y') Z = afTri L lam X Y Z + afTri L lam X Y' Z := by
  funext w z
  simp only [afTri, Pi.add_apply, Pack.af_add_snd, smul_add, integralZ_add]

theorem afTri_add_thd :
    afTri L lam X Y (Z + Z') = afTri L lam X Y Z + afTri L lam X Y Z' := by
  funext w z
  simp only [afTri, Pi.add_apply, Pack.af_add_thd, smul_add, integralZ_add]

theorem afTri_csmul_fst :
    afTri L lam (b • X) Y Z = b • afTri L lam X Y Z := by
  funext w z
  simp only [afTri, Pi.smul_apply, Pack.af_smul_fst, smul_comm (_ : K) (_ : KC), int_tri_smul]

theorem afTri_csmul_snd :
    afTri L lam X (b • Y) Z = b • afTri L lam X Y Z := by
  funext w z
  simp only [afTri, Pi.smul_apply, Pack.af_smul_snd, smul_comm (_ : K) (_ : KC), int_tri_smul]

theorem afTri_csmul_thd :
    afTri L lam X Y (b • Z) = conj b • afTri L lam X Y Z := by
  funext w z
  simp only [afTri, Pi.smul_apply, Pack.af_smul_thd, smul_comm (_ : K) (_ : KC), int_tri_smul]

theorem afTri_smul_fst :
    afTri L lam (a • X) Y Z = a • afTri L lam X Y Z := by
  rw [← algebraMap_smul KC, afTri_csmul_fst, algebraMap_smul]

theorem afTri_smul_snd :
    afTri L lam X (a • Y) Z = a • afTri L lam X Y Z := by
  rw [← algebraMap_smul KC, afTri_csmul_snd, algebraMap_smul]

theorem afTri_smul_thd :
    afTri L lam X Y (a • Z) = a • afTri L lam X Y Z := by
  rw [← algebraMap_smul KC, afTri_csmul_thd,
    show conj (algebraMap K KC a) = algebraMap K KC a from KC.conj_ofK a, algebraMap_smul]

@[simp] theorem afTri_zero_fst : afTri L lam 0 Y Z = 0 := by
  simpa using afTri_smul_fst L lam 0 0 Y Z

@[simp] theorem afTri_zero_snd : afTri L lam X 0 Z = 0 := by
  simpa using afTri_smul_snd L lam 0 X 0 Z

@[simp] theorem afTri_zero_thd : afTri L lam X Y 0 = 0 := by
  simpa using afTri_smul_thd L lam 0 X Y 0

end

namespace Single

/-! ## Self-interaction -/

/-- Pair symmetries for the cubic operator; basic regularity properties,
and the variational identity for the quartic action. -/
structure Mixed : Prop where
  test (L lam : K) {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
      {w : Word} (hw : IntWord w) {b : Rad} (hb : Pack.RadNice b) :
    let f := fun u v => lam ^ afGap w u v • Pack.kip2 b (Pack.af L (X u) (Y v) (Z (u + v - w)))
    Pack.kip2 b (afTri L lam X Y Z w) = (∫ᶻ u, (∫ᶻ v, f u v ∂gridZ) ∂gridZ) ∧
      LiftsOn (Function.uncurry f) ({w | IntWord w} ×ˢ {w | IntWord w})
  comm (L lam : K) {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    afTri L lam X Y Z = afTri L lam Y X Z
  last (L lam : K) {X Y Z W : Sheaf}
      (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) (hw : W.Plain) :
    afQuart L lam X Y Z W = afQuart L lam X Y W Z
  pair (L lam : K) {X Y Z W : Sheaf}
      (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) (hw : W.Plain) :
    afQuart L lam X Y Z W = afQuart L lam Z W X Y
  tri_price {L lam : K} {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
      {p a b c : ℝ} (hp : p ≤ 0) (pL : Price 0 L) (pl : Price p lam)
      (px : Price a X) (py : Price b Y) (pz : Price c Z) :
    Price (3 * p + a + b + c - fee) (afTri L lam X Y Z)
  tri_arc {L lam : K → K} {X Y Z : K → Sheaf}
      (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
      (hz : ∀ t ∈ delta, (Z t).Plain)
      (aL : Arc L) (al : Arc lam) (ax : Arc X) (ay : Arc Y) (az : Arc Z) :
    Arc (fun t => afTri (L t) (lam t) (X t) (Y t) (Z t))
  tri_joint {P R : Type} [Reps P R] {U : Set P} {L lam : P → K} {X Y Z : P → Sheaf}
      (hx : ∀ t ∈ U, (X t).Plain) (hy : ∀ t ∈ U, (Y t).Plain) (hz : ∀ t ∈ U, (Z t).Plain)
      (lL : LiftsOn L U) (ll : LiftsOn lam U)
      (lx : Sheaf.Joint X U) (ly : Sheaf.Joint Y U) (lz : Sheaf.Joint Z U) :
    Sheaf.Joint (fun t => afTri (L t) (lam t) (X t) (Y t) (Z t)) U

  quart_arc {L lam : K → K} {X Y Z W : K → Sheaf}
      (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
      (hz : ∀ t ∈ delta, (Z t).Plain) (hw : ∀ t ∈ delta, (W t).Plain)
      (aL : Arc L) (al : Arc lam) (ax : Arc X) (ay : Arc Y) (az : Arc Z) (aw : Arc W) :
    Arc (fun t => afQuart (L t) (lam t) (X t) (Y t) (Z t) (W t))
  grad (lam : K) {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    HasDifZ (fun t => afAction lam (X t)) 0 1
      (budPair lam (afG lam (X 0)) (difZ X 0 1))
  single (L lam : K) {u v : Word} (hu : IntWord u) (hv : IntWord v) (r : Word)
      (x y z : Rad) :
    afTri L lam (Pi.single u x) (Pi.single v y) (Pi.single r z) =
      Pi.single (u + v - r) (lam ^ afGap (u + v - r) u v • Pack.af L x y z)
  inflate (L lam a : K) {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    afTri L lam (X.inflate a) (Y.inflate a) (Z.inflate a) =
      (afTri L (lam * a ^ 2) X Y Z).inflate a

/-- Self-interaction **preserves** the width. -/
structure Retention : Prop where
  tight {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) (L lam : K)
      {X Y Z : Sheaf} (hx : X.Tight C ext p) (hy : Y.Tight C ext p) (hz : Z.Tight C ext p) :
    (afTri L lam X Y Z).Tight C ext p
  fits {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Housed ext p) (L : K) {lam : K}
      (hl : lam ≠ 0 → C.Fits p)
      {X Y Z : Sheaf} (hx : X.Fits C ext p) (hy : Y.Fits C ext p) (hz : Z.Fits C ext p) :
    (afTri L lam X Y Z).Fits C ext p
  triple {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) (L : K)
      {u v w : Word} {x y z : Rad}
      (hx : Sheaf.Tight C ext p (Pi.single u x))
      (hy : Sheaf.Tight C ext p (Pi.single v y))
      (hz : Sheaf.Tight C ext p (Pi.single w z)) :
    Sheaf.Tight C ext p (Pi.single (u + v - w) (Pack.af L x y z))

/-- The log-scale dependence within a valid canopy amounts to an
energy term with scalar coefficient. Used also in proving width retention. -/
structure LogLaw : Prop where
  orth {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) {u v : Word} (hne : u ≠ v)
      {X Y : Sheaf} (hx : X.Tight C ext p) (hy : Y.Tight C ext p) :
    Pack.kip2 (X u) (Pack.mADens 1 (Y v)) = 0
  slope (L lam : K) {X : Sheaf} (hx : X.Cased) :
    afLog L lam X = afG lam X + (L * budMass lam X) • (Trio.scalar 1).bend X

/-- Self-interaction along motions. -/
structure Covariance : Prop where
  act (r : KS3) (α : Word) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.act r α) = (afLog L lam X).act r α
  shift {t : K} (ht : Price 100 t) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.shift t) = (afLog L lam X).shift t
  dil {a : K} (ha : Price 100 (a - 1)) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.dil a) = a⁻¹ • (afLog (L - K.log a) lam X).dil a

/-! ## Ward identities -/

/-- Single-site Ward identities. The color-phase force vanishes in the
divided sense, the angular and temporal balances use the ordinary pairing.
The dilation law includes the dilation anomaly of flat scattering. -/
structure Ward : Prop where
  af_time (lam : K) {X : Sheaf} (hx : X.Cased) :
    budPair lam (afG lam X) (X.rTime 0) = 0
  af_turn (lam : K) {X : Sheaf} (hx : X.Cased) (a : Fin 3 → K) :
    budPair lam (afG lam X) (X.rTurn a) = 0
  af_dil (lam : K) {X : Sheaf} (hx : X.Cased) :
    budPair lam (afG lam X) X.rDil = -2 * afAction lam X - budMass lam X ^ 2 / 2
  af_tap (lam : K) {X : Sheaf} (hx : X.Cased) (j : Clr) :
    phaseTap lam (afG lam X) X j = 0
  action_dil {a : K} (ha : Price 100 (a - 1)) (lam : K) {X : Sheaf} (hx : X.Cased) :
    afAction lam (X.dil a) = afAction lam X - K.log a * budMass lam X ^ 2 / 2

  tune_time (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) :
    budPair lam (X.detune Ω ν) (X.rTime 0) = 0
  tune_turn (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) (a : Fin 3 → K) :
    budPair lam (X.detune Ω ν) (X.rTurn a) =
      -budPair lam (X.detune (cross3 a Ω) 0) X / 2
  tune_dil (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) :
    budPair lam (X.detune Ω ν) X.rDil = 0
  tune_tap (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) (j : Clr) :
    phaseTap lam (X.detune Ω ν) X j = 0

  bend_time (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) :
    budPair lam (Y.bend X) (X.rTime 0) = ∫ᶻ n, Y.second n * budρ lam X n ∂kProb2
  bend_turn (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) (a : Fin 3 → K) :
    budPair lam (Y.bend X) (X.rTurn a) = Y.pair ((budTrio lam X).rTurn a)
  bend_dil (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) :
    budPair lam (Y.bend X) X.rDil = -(∫ᶻ n, Y.first n * budρ lam X n ∂kProb2)
  bend_tap (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) (j : Clr) :
    phaseTap lam (Y.bend X) X j = 0

end Single

/-- Single-site API. -/
class SingleTheory : Prop where
  trios : Single.Fields
  moves : Single.Movement
  tunes : Single.Tunes
  moments : Single.Moments
  bends : Single.Bends
  mixedAF : Single.Mixed
  retainAF : Single.Retention
  logsAF : Single.LogLaw
  covAF : Single.Covariance
  wards : Single.Ward

variable [SingleTheory]

namespace afG
open SingleTheory

/-! ## Some specializations -/

theorem tight {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Firm ext p) (lam : K) {X : Sheaf}
    (hx : X.Tight C ext p) : (afG lam X).Tight C ext p :=
  retainAF.tight hc 0 lam hx hx hx

theorem fits {C : Canopy} {ext : Bool} {p : ℝ} (hc : C.Housed ext p) {lam : K}
    (hl : lam ≠ 0 → C.Fits p) {X : Sheaf} (hx : X.Fits C ext p) :
    (afG lam X).Fits C ext p :=
  retainAF.fits hc 0 hl hx hx hx

theorem price {lam : K} {X : Sheaf} (hx : X.Plain) {p q : ℝ}
    (hp : p ≤ 0) (pl : Price p lam) (px : Price q X) :
    Price (3 * p + 3 * q - Single.fee) (afG lam X) := by
  rw [show 3 * p + 3 * q = 3 * p + q + q + q by ring]
  exact mixedAF.tri_price hx hx hx hp .zero pl px px px

theorem arc {lam : K → K} {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain)
    (al : Arc lam) (ax : Arc X) :
    Arc (fun t => afG (lam t) (X t)) :=
  mixedAF.tri_arc hx hx hx (.const 0) al ax ax ax

theorem joint {P R : Type} [Reps P R] {U : Set P} {lam : P → K} {X : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (ll : LiftsOn lam U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => afG (lam t) (X t)) U :=
  mixedAF.tri_joint hx hx hx (.const 0) ll lx lx lx

omit [SingleTheory] in
@[simp] theorem zero (lam : K) : afG lam 0 = 0 := afTri_zero_fst 0 lam 0 0

omit [SingleTheory] in
theorem smul (a lam : K) (X : Sheaf) :
    afG lam (a • X) = a ^ 3 • afG lam X := by
  rw [afG, ← afTri_diag, afTri_smul_fst, afTri_smul_snd, afTri_smul_thd,
    smul_smul, smul_smul, pow_succ, pow_two]
  rfl

theorem inflate (a lam : K) {X : Sheaf} (hx : X.Plain) :
    afG lam (X.inflate a) = (afG (lam * a ^ 2) X).inflate a :=
  mixedAF.inflate 0 _ _ hx hx hx

theorem act (r : KS3) (α : Word) (lam : K) {X : Sheaf} (hx : X.Plain) :
    afG lam (X.act r α) = (afG lam X).act r α :=
  covAF.act _ _ _ _ hx

theorem shift {t : K} (ht : Price 100 t) (lam : K) {X : Sheaf} (hx : X.Plain) :
    afG lam (X.shift t) = (afG lam X).shift t :=
  covAF.shift ht _ _ hx

theorem dil [FitTheory] {a : K} (ha : Price 100 (a - 1)) (lam : K) {X : Sheaf}
    (hc : X.Cased) :
    afG lam (X.dil a) =
      a⁻¹ • (afG lam X - (K.log a * budMass lam X) • (Trio.scalar 1).bend X).dil a := by
  rw [afG, covAF.dil ha _ _ hc.plain, logsAF.slope _ _ hc]
  rw [zero_sub, neg_mul, neg_smul, sub_eq_add_neg]

end afG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
