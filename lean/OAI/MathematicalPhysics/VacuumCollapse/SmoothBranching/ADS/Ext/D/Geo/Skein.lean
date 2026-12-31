module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core

/-!
# Short-chord tests

Criteria for use of the short optical geometry (ADS dann). We already
have the basic geometry interface (`Coil`) with prices, margins and some
widths. Here we request some sharper maneuvers:

* `Echo`: mobility through an actual effective edge. The analytic
  requirements can be highly anisotropic, e.g., near a light taper
  which may itself be much narrower than even the depth **unit**.
  Returns a `Short` ping; see `Echo.Core`.
* `Pair`: probing geometry data; interactions.
  These include the factor availability / clearance criteria for
  assigning parts of a spectral grammar. See `Tabs`. In particular,
  we test velocities at actual encounters along rays, needing both
  separation and precision.
  And we test some angular guards (`Glass`) as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Silo.Tabs Stave Wing DSL T.Glide
open scoped Matrix

section
variable [Zoom]

/-- A coil with width prices. -/
structure Skein extends Coil where
  /-- Cost of the taper. -/
  cut : ℝ
  /-- Overhead on anisotropic widths. -/
  ζ : ℝ

namespace Skein
variable (c : Skein)

/-- Allow ordinary or narrow light taper. Require a narrow
one to plate off past its scale, and be on the positive side
of depth zero. -/
structure Spun : Prop extends c.Tuned where
  ζ_lo : 1e8 * c.buffer ≤ c.ζ
  ζ_hi : c.ζ ≤ c.pitch
  cut_ge : 2 * c.fee ≤ c.cut
  gap : ExactPrice c.cut (c.taper.hi - c.taper.lo)
  narrow : 2 * c.fee < c.cut → 0 ≤ c.taper.lo ∧ Price c.cut c.taper.lo

abbrev Plausible : Echo.Stool → Prop := Echo.Plausible c.fee c.cut c.ζ

abbrev Sees : ℝ → (K → K4) → Prop := Echo.Sees c.b c.fee c.cut c.ζ

/-- A placement with **arbitrary** time/axis shifts.
In particular, for geometry in the presence of changing observer,
there needn't be analytic control on the observer path. -/
def Holds (w : Wing K) : Prop :=
  ∃ t z, w = Breeze.wing (.az t z) c.wing

theorem holds : c.Holds c.wing := ⟨0, 0, by rw [Rotate.Iso.az_zero, Breeze.wing_ident]⟩

/-! ## Legs -/

/-- An actual swoop between two **unwrapped** positions, in the original
coil placement. Direction is input to observation. -/
def Step (X X' : K4) : Prop :=
  ∃ l s t,
    0 < c.wing.chart.light (l, s) ∧ 0 < c.wing.chart.light (l, t) ∧
    c.pocket (l, s) = X ∧ c.pocket (l, t) = X' ∧
    ((s ≤ t ∧ 0 < c.wing.warp.minus (c.wing.warp.bend (l, s))) ∨
     (t ≤ s ∧ 0 < c.wing.warp.plus (c.wing.warp.bend (l, s))))

/-- Criterion for the legs of an effective edge. Direction is observation
to input (child). The steps include arbitrary slides; one can thus
use actual swoops even in shifted placements. -/
structure Leg (obs child : K4) : Prop where
  outer : obs ∈ c.b.pocketBand
  inner : child ∈ c.b.pocketBand
  shallow : min (obs 2) (child 2) ≤ 2e-7*c.diam → obs 2 < child 2
  steps : ∃ y, Turn (y / c.b.a) ∧ ∀ t z, c.Step (child + ![t,z,0,y]) (obs + ![t,z,0,y])

/-- Velocity criterion at any child of the short ride. -/
structure Tangent (u v : K4) : Prop where
  band : u ∈ c.b.pocketBand
  y : v 3 = 1
  future : v 0 ∈ Set.Icc 0.9 1.1
  null : v ⬝ᵥ (c.b.gPocket u *ᵥ v) = 0
  axial : c.k = 0 → (c.b.gPocket u *ᵥ v) 1 = 0
  radial : Price c.fee (v 2)

end Skein
end

open Echo in
/-- Mobility contract for short-chord geometry. -/
class Echo : Prop where
  short : ∀ [Zoom] {B : Type} {c : Skein} {w : B → Wing K}
    {p : Stool} {m : DSL.Move} {band : ℝ},
    c.Spun → (∀ i, c.Holds (w i)) → (∀ i, Made (ruling (w i))) →
    c.Plausible p → p.rows ⊆ c.b.pocketBand →
    m.Legal band → 0 ≤ band → band ≤ c.ζ / 10 →
    Short c.b.pocketChart p c.ζ (gapCost c.fee m) c.fee c.diam c.Leg c.Tangent
      (rideOp (fun i => ruling (w i)) m)

/-! ## Probe tests -/

namespace Skein
variable [Zoom]

/-- Oriented center. -/
def center (c : Skein) (y : K) : K := if c.rev then -y else y

/-- Distinguishable short chords. In case of equal length price,
we ask for pitch or sector separation. -/
structure Distinct (c d : Skein) : Prop where
  same : c.b = d.b
  split : c.fee = d.fee →
    Low c.fee (c.k * c.d.pi - d.k * d.d.pi) ∨
      ∀ y z, c.Center y → d.Center z → ∀ t, Turn (t / c.b.a) →
        Low c.fee (c.center y - d.center z + t)

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- On encounters we may require agreement of the relevant
nominal metric with the Cartesian one. -/
def Agrees (c : Skein) (w : V → Wing K) (g : V → K4 → M4) : Prop :=
  ∀ v x, Bright ((w v).chart.pad x) → g v x = c.b.gCart x

/-- Occupancy validity. -/
def Occupies (w : V → Wing K) (occ : Set (State ρ)) : Prop :=
  ∀ v x, Bright ((w v).chart.pad x) → (v, x) ∈ occ

/-- Probe hypothesis. A non-generic probe meeting the wing
is an arc test paying pose fees. -/
def Fair (c : Skein) (w : V → Wing K) (P : Weather ρ) (ω b : ℝ) : Prop :=
  ∀ q ∈ P \ iso (1000 * b), (∃ i ∈ q.scale.dom,
    Bright ((w (q.visit i).1).chart.pad (q.visit i).2)) →
    ∃ a, q = ray a ∧ c.Sees ω (fun t => (a t).2)

/-- Funding for a wing at probe bandwidth W, yaw clearance σ
and geometry width b. -/
structure Funded (c : Skein) (w : V → Wing K) (P : Weather ρ) (W σ b : ℝ) : Prop where
  spun : c.Spun
  holds (v) : c.Holds (w v)
  valid : Weather.Valid P
  width : 0 ≤ W
  yaw : 0 ≤ σ
  limit : 10 * (W + 2 * σ) ≤ c.ζ
  pays : 100 * c.cut ≤ b
  standard : Standard b (fun v => ruling (w v))
  healthy (v x) : Bright ((w v).chart.pad x) → Healthy (c.b.gCart x)
  fair : c.Fair w P (W + 2 * σ) b

/-- Funding for a stave. Includes probes of nominal. -/
structure Bill (c : Bool → Skein) (P : Weather ρ) (r : Gear) (W σ : ℝ)
    (g : V → K4 → M4) (s : V → Stave K) (m : V → Mast) : Prop where
  untiled : r.tiled = false
  quality : Stave.Quality r g s
  mast : Mast.Quality r s m
  funded (e) : (c e).Funded (fun v => (s v).wing e) P W σ r.b
  nominal : ∀ q ∈ P \ iso (1000 * r.b),
    Solid q.scale (fun i => g (q.visit i).1 (q.visit i).2)

/-- Coupon: can play functions of renormalized stretch. -/
def Coupon (c : Skein) (r : V → Ruling) (P : Weather ρ) (W : ℝ) : Prop :=
  ∀ L : K, Price (-c.fee) L⁻¹ → ∀ u : K → KC, UniformZ W u →
    ∀ band, (palette r band).Allows (Air P) (fun _ z =>
      let p := (r z.1).warp
      u (p.stretch (p.bend z.2) / L))

end Skein

/-! ## Earnings -/

open Skein

/-- Probe and interactions contract for short-chord geometry.
In `cross_hem` the short chord is the later stave, in
`cross_lapel` the earlier ruling. -/
class Pair : Prop where
  ready : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Skein}
    {w} {P : Weather ρ} {W σ b : ℝ},
    c.Funded w P W σ b → Ready P W (fun v => ruling (w v))
  coupon : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Skein}
    {w} {P : Weather ρ} {W σ b : ℝ},
    c.Funded w P W σ b → c.Coupon (fun v => ruling (w v)) P W
  solo : ∀ [Zoom] {ρ : Type} [Finite ρ] {c} {P : Weather ρ}
    {r} {W σ} {g s m},
    Bill c P r W σ g s m → Solo P r W g s m
  cross : ∀ [Zoom] {ρ : Type} [Finite ρ] {c} {P : Weather ρ}
    {r} {W σ} {g s m} {d : Skein} {w},
    Bill c P r W σ g s m →
    (∀ e, (c e).Agrees (fun v => (s v).wing e) g) →
    d.Funded w P W σ r.b →
    (∀ e, (c e).Distinct d) →
    Cross P r W g s m (fun v => (w v).chart) (fun v => (ruling (w v)).velocity)
  cross_hem : ∀ [Zoom] {ρ : Type} [Finite ρ] {c} {P : Weather ρ}
    {r} {W σ} {g s m} {d},
    Bill c P r W σ g s m →
    (∀ e, (c e).Agrees (fun v => (s v).wing e) g) →
    Ready P W d →
    (∀ e, ∃ occ, Occupies (fun v => (s v).wing e) occ ∧
      Pair.Hem P W σ r.b (c e).b.gCart occ d) →
    Cross P r W g s m (fun v => (d v).chart) (fun v => (d v).velocity)
  cross_lapel : ∀ [Zoom] {ρ : Type} [Finite ρ] {P : Weather ρ}
    {r : Gear} {W σ} {g s m} {d : Skein} {w} {occ},
    d.Funded w P W σ r.b →
    d.Agrees w g →
    Occupies w occ →
    Solo P r W g s m → Stave.Quality r g s →
    Pair.Lapel P W σ r d.b.gCart occ s m →
    Cross P r W g s m (fun v => (w v).chart) (fun v => (ruling (w v)).velocity)

  glass_arc : ∀ [Zoom] {s : K → Stave K} {e : Bool} {x : K → K4}
    {c : Skein},
    c.Spun → (∀ t, c.Holds ((s t).wing e)) → (∀ t, ((s t).wing e).chart.Legal) →
    c.Sees 0 x → (∃ t ∈ delta, Bright (((s t).wing e).chart.pad (x t))) →
    Tabs.arc.Quiet 0 (fun t => ((s t).wing e).chart.pad (x t)) ∧
      ∀ τ (g : K → K4 → M4), Arc (fun t => Pen.Glass.V τ (g t) (s t) (some e) (x t))
  glass_probe : ∀ [Zoom] {s : K → Stave K} {x p : K → K4}
    {e pitch : ℝ} {band : K} {c : Bool → Skein},
    (∀ t, (s t).sail.flag = 0) →
    (∀ j, (c j).Spun) → (∀ t j, (c j).Holds ((s t).wing j)) →
    (∀ t j, ((s t).wing j).chart.Legal) →
    (∀ j, (c j).pitch = pitch) →
    (∀ j, (∃ t ∈ delta, Bright (((s t).wing j).chart.pad (x t))) →
      (c j).Sees (3.5 * pitch) x) →
    ExactPrice (3 * pitch) band →
    Arc p → ExactPrice e (p 0) →
    (∀ t ∈ delta, High (e + 3.5 * pitch) (p t - p 0)) →
    ∀ τ g, Pen.Glass.Probe e τ g s (fun _ _ => band) x p

/-! ## Simple funding bookkeeping -/

namespace Skein

variable [Zoom] {ρ : Type} {c : Skein}
  {P P' : Weather ρ} {W σ W' σ' b : ℝ} {w : (ρ → K) → Wing K}

theorem Fair.mono (h : c.Fair w P W b) (s : P' ⊆ P) (hw : W' ≤ W) :
    c.Fair w P' W' b := by
  intro q hq hb
  obtain ⟨a, rfl, ha⟩ := h q ⟨s hq.1, hq.2⟩ hb
  exact ⟨a, rfl, Echo.Sees.mono ha le_rfl le_rfl le_rfl hw⟩

theorem Funded.mono (h : c.Funded w P W σ b) (s : P' ⊆ P)
    (hw : 0 ≤ W') (hy : 0 ≤ σ') (hle : W' + 2 * σ' ≤ W + 2 * σ) :
    c.Funded w P' W' σ' b := {
  h with
  valid := h.valid.sub s
  width := hw
  yaw := hy
  limit := le_trans (by gcongr) h.limit
  fair := h.fair.mono s hle
}

theorem Bill.mono {cs r g slots m}
    (h : Bill cs P r W σ g slots m) (s : P' ⊆ P)
    (hw : 0 ≤ W') (hy : 0 ≤ σ') (hle : W' + 2 * σ' ≤ W + 2 * σ) :
    Bill cs P' r W' σ' g slots m := {
  h with
  funded e := (h.funded e).mono s hw hy hle
  nominal q hq := h.nominal q ⟨s hq.1, hq.2⟩
}

namespace Spun
export Echo (short)
export Pair (glass_arc)
end Spun

namespace Funded
export Pair (ready coupon cross_lapel)
end Funded

namespace Bill
export Pair (solo cross cross_hem)
end Bill

end Skein

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
