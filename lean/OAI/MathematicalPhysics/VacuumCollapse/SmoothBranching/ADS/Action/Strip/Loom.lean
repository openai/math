module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Parity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Port
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Internal interfaces for the strip construction

Compare ADS xlocal “Strip”. There are three steps:

* Prepare histories with the conormal costs already in place, but not yet
  satisfying the gauges (`Preparation`).
* Put those histories into the retarded gauges, retaining both the conormal
  and the smoother costs (`Solver`).
* Extract the seed and its estimates in all formats. This step includes the
  slide of the sheet, and culminates in a calibration of the angular density.

The first two steps are delimited here. We maintain a pair of histories,
working both against the pump in the smoother costs, and across the pair
in conormal costs. In the preparation, the smoother history uses an erased
pulse; afterwards it supplies both an accurate sheet parameter and the
leading terms (in an appropriate parity class) of the smoother forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology

open Years WGeo RM CEFE Ruler
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section

/-! ## History pairs -/

/-- Two phases on the cylinder, each with a map to launch coordinates. -/
structure Diptych where
  /-- Smoother phase. -/
  quiet : ESU → Phase
  /-- Phase for actual evolution. -/
  live : ESU → Phase
  /-- Along with the smoother phase we will maintain a smoother map.
  Its pullback of a sheet parameter sets the conormal coordinate. -/
  pale : ESU → V 4
  /-- Along with the actual phase we need a geometric identification. -/
  exit : ESU → V 4

variable [Request] [Design] [Scene] [Dial] [Fleet]

abbrev Album := Control → Diptych

section
variable [Stage] [Launch.Decks] [Wave.Puffer] [Yard] [Voyage] [UIdx]

/-- Conditions through time `time last`; unaltered before `time old`;
on-shell from `time start`. -/
structure Tagged (old start last : ℝ) (w : Control) (a : Diptych) : Prop where
  quiet : Book (time (last+1)) (time last) a.quiet
  live : Book (time start) (time last) a.live
  pale : Cm ESU ∞ a.pale
  exit : Cm ESU ∞ a.exit
  before : ∀ p : ESU, p.1 ≤ time old →
    a.quiet p = pump p ∧ a.live p = pump p
  same : w.1 ≤ 1/2 → a.live = a.quiet
  dock : ∀ p ∈ iSlab (Icc (time start) (time last)),
    a.exit p ∈ Launch.deck ∧
    (Canvas.factor 1 (a.exit p) = 0 ↔ ESU.z p = 0) ∧
    (ESU.z p = 0 → Canvas.mark 1 (a.exit p) = Yard.mark (ESU.stereo p)) ∧
    (0 < ESU.z p → (ESU.z p ^ 2)⁻¹ • (a.live p).metric =
      pull (Canvas.phys 1 (Launch.launch w) (a.exit p))
        (Matrix.of fun i j => Ederiv j a.exit p i))

/-- Family continuity of derivatives. -/
def Strings (g : Control → ESU → Phase) : Prop :=
  ∀ v : List (Fin 4), ContinuousOn
    (fun q : Control × ESU => Ederivs v (g q.1) q.2)
    (controlSet ×ˢ iSlab (Iic (time 12)))
end

/-! ## Prices -/

/-- Ordinary estimates, in particular for the smoother problem. -/
def SmoothQuote [Stage] (x : Hy (V 4)) (a : Hy Diptych) : Prop :=
  AllJetAt rope m (read (a.quiet - pump)) x ∧
  AllJetAt rope m (read (residual a.quiet)) x ∧
  AllJetAt coin (M ^ (0.35 : ℝ)) (read a.pale - id) x

/-- Conormal prices across a pair of phases.
Mid means one inverse width; Low means none. Residuals
get an inverse factor of r2 (the strip scale). -/
structure Bill (q : Hy (V 4 → ℝ)) (n ν : Hy ℝ)
    (f g : Hy (ESU → Phase)) (k : ℕ) (x : Hy (V 4)) : Prop where
  phase : Mid coin k q r2 n x ν (read (g - f))
  conn : Low coin k q r2 n x ν (fun y => (read (g - f) y).a)
  res : Mid coin k q r2 n x (ν / r2) (read (residual g - residual f))
  row : Low coin k q r2 n x (ν / r2) (fun y => (read (residual g - residual f) y).F)

/-- Conormal prices for the point-map difference in output;
its movement is particularly small. -/
def MapBill (q : Hy (V 4 → ℝ)) (δ : Hy (V 4 → V 4))
    (k : ℕ) (x : Hy (V 4)) : Prop :=
  Low coin k q r2 m x (r2 * m) δ ∧ Low coin k q r2 m x m (fderiv ℝ δ)

variable [Stage] [Launch.Decks] [Wave.Puffer] [Yard]

def Diptych.opt [UIdx] (a : Diptych) := optic ∘ read a.pale

def Quote (a : Hy Diptych) (x : Hy (V 4)) : Prop :=
  SmoothQuote x a ∧ ∀ k, Bill a.opt m m a.quiet a.live k x

/-! ## Solver -/

section
variable [Voyage]

structure Ungauged (a : Hy Album) : Prop where
  valid : Ev (∀ w ∈ controlSet,
    Tagged (-8) (-3) 12 w (a w) ∧ (a w).exit = (a w).pale)
  cont : Ev (Strings (Diptych.quiet ∘ a) ∧ Strings (Diptych.live ∘ a))
  price {w : Hy Control} : Ev (w ∈ controlSet) →
    Across (plate fabric) (Quote (a w))

structure Stitched [Primitive] (a b : Hy Album) : Prop where
  valid : Ev (∀ w ∈ controlSet,
    Tagged (-9) (-1) 6 w (b w) ∧ Gauged (time 6) (b w).live)
  cont : Ev (Family (Diptych.quiet ∘ b) ∧ Family (Diptych.live ∘ b))
  price {w : Hy Control} : Ev (w ∈ controlSet) →
    Across (mat (time 7)) fun x =>
      Quote (b w) x ∧
      (∀ k, MapBill (b w).opt (read ((b w).exit - (b w).pale)) k x) ∧
      AllJetAt rope m (read ((b w).pale - (a w).pale)) x ∧
      AllJetAt rope (m ^ 2) (read (residual (b w).quiet - residual (a w).quiet)) x

end

/-- Putting an album into gauge. -/
class Solver [Primitive] : Prop where
  stitch [Voyage] (a : Hy Album) (ha : Ungauged a) : ∃ b : Hy Album, Stitched a b

/-! ## Preparation

For the preparation we require also two more items: identification of
the input point map, and parity calibration (as in `Parity.split`).
-/

variable [Align.Stands] [Launch.Motives]

open Soft.Geo in
structure Admission [Voyage] (a : Hy Album) : Prop where
  input : Ungauged a
  stand : Ev (∀ w ∈ controlSet, ∀ x ∈ plate fabric, read (a w).pale =ᶠ[𝓝 x] Align.stand.map)
  parity {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    ∃ g : Hy (ESU → Phase),
      Ev ((∀ p ∈ ESU.half, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (flare g) q) ∧
        pullPhase .inversion g = g) ∧
      Tube span strap
        (m + M ^ (0.05 : ℝ) * ‖Launch.amp w‖)
        (head (a w).quiet - flare (linLight (Launch.amp w)) - flare g)

class Preparation : Prop where
  albums [Voyage] : ∃ a : Hy Album, Admission a

/-! ## A few additional estimates used for calibration -/

variable [Seed]

/-- Last internal interface: the extracted seed has (in addition to the
`Basic`, `Parity`, `PortAPI` and `Ribbon` specifications) these angular
estimates for its point map.

Here is the situation. We consider `κ`, the seed point map read in polar
coordinates. Because the seed history has been gauged, `κ` is slightly
different from the point map supplied for launch, and it matters for
calibration how **much** different: we will even be reading some second
derivatives, albeit only the ones involving angular derivatives. And,
the sheet coordinate at the image is taken into account accurately by
the slide. -/
class Fitup : Prop where
  estimates [Voyage] : Ev (∀ w ∈ controlSet,
    ∀ t ∈ Icc (time 1) (time 2),
    ∀ θ : V 3, rad θ = 1 → ∀ χ ∈ Icc (0.8 * r0) (1.2 * r0),
    let x := vecT t (χ • θ)
    let κ := read (seam w)
    let f := κ - Align.stand.map
    let u := rim (slide w) t θ - χ
    jnorm 1 f x ≤ m ^ (0.9 : ℝ) ∧
    |Launch.u (κ x) - u| ≤ r2 ^ (0.8 : ℝ) * (m + |u|) ∧
    ∀ v : V 3, θ ⬝ᵥ v = 0 → ‖v‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ f) x up (vecT 0 v)‖ ≤
      M ^ (0.2 : ℝ) * (m / (m + |u|) + m ^ (0.8 : ℝ)))

end

/-! ## Shared pump estimates -/

variable [Request] [Design] [Scene] [Stage] [StageOK] {x : Hy (V 4)}

lemma pump_price (hx : Ev (x ∈ dish)) :
    AllJetAt coin (M ^ (0.483 : ℝ)) (read pump) x := by
  intro k
  refine (viaWords hx (StageOK.background.mono fun h => h.smooth _)).mpr fun v _ => ?_
  have : Ev (‖Ederivs v pump (ESU.exp x)‖ ≤ M ^ (0.483 : ℝ)) :=
    (StageOK.small v).mono fun h => h _
  aprice [this]

variable [Sparse] [Yard] [Soft.Geo.Match]

lemma residue_price (hx : Ev (x ∈ dish)) (j : ℕ) :
    AllJetAt coin (m ^ j) (read (residual pump)) x := by
  intro k
  refine (viaWords hx (StageOK.background.mono fun h => residual_cm h.smooth _)).mpr fun v _ => ?_
  have ht : Ev (1 ≤ Soft.Geo.margin) := by unfold Soft.Geo.margin; price []
  have : Ev (‖Ederivs v (residual pump) (ESU.exp x)‖ ≤ m ^ j) := by
    filter_upwards [Soft.Geo.Match.error v j,hx,ht] with i he h h'
    exact he _ (mapsExp h).2 ((abs_le.mpr h.1).trans h')
  aprice [this]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
