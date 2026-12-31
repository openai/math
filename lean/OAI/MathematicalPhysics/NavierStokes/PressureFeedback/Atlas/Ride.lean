module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol

/-!
# Clearance: which motion, which leg?

We need geometry for:
* the actual cleared motion, issued for every P-angle offset,
* a shorter version from the parking gate,
* an expansion even back through the second winding for passive labels.

Use Ride to treat them together. The parking ride is available at
every angle offset too; in the first winding we can price even the
passives with it. In contrast, for K we want the raw
ride on a different domain where we owe passive prices only relatively late.

Also keep here the interface to the RX tracks. On J we access
one formula on the whole suffix. Elsewhere we can
point to a short patch. In both cases the patch comparisons are
identities, through a static rotor in the rough case only.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField Set PressureFeedback PortEnvironment MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] [p : Params]

open Ports VorticityClearance SupplementaryPaths

open Filter
open scoped Topology

/-! ## Reading Atlas on the tracks -/

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall Act Encore
  Material.Farm LaunchLabels.Address WindingPlacement.Interlude
  ReferenceMotion.Plate Repinning.Base VorticityClearance.Cleared VorticityClearance.Rough

/-- Three kinds of placement; see above. -/
inductive Ride where
| raw : Angle → Ride
| park : Angle → Ride
| rough

namespace Ride

def σ : Ride → Angle
| .raw a | .park a => a
| .rough => 0

def i : Ride → ℕ
| .park _ => t2.m
| .raw _ | .rough => nodeV

def y : Ride → Pose
| .raw a => rawPose a
| .park a => Cleared.Y a t2.m
| .rough => Rough.y

def dom : Ride → Set Point
| .raw _ => Launch.K.domain
| .park _ => full t2.m
| .rough => full nodeV

def core : Ride → Set Point
| .raw _ => Launch.K.work
| .park _ => LaunchDepth.Track.screen t2 t2.m ×ˢ sparkCore
| .rough => LaunchDepth.Track.screen t2 nodeV ×ˢ sparkCore

/-- Label rotor (to read the placement). -/
def q : Ride → ℕ → Chart
| .raw _ | .park _ => fun _ => id
| .rough => fun j => (Rough.rotor j).send

abbrev b (r : Ride) := brand r.σ
abbrev clock (r : Ride) := LaunchDepth.Track.screen t2 r.i
abbrev atm (r : Ride) := Cleared.x.shorter t2 r.i

/-- Active vertical width. Comes from heights at depth:
before the neck, on a leg with pair bound, we pay height
a bit less than inverse depth squared. -/
def height (r : Ride) (t : 𝓡) := min roof (boost (-0.1) / (depth r.i t) ^ 2)

/-- Whole-room height: shortened to admit passive residuals. -/
def sight (r : Ride) (t : 𝓡) : ℝ := by
  classical
  exact if r = .rough then paperZ else r.height t

end Ride

abbrev row (σ : Angle) := (Cleared.pass σ).row
abbrev canon := Cleared.tail
abbrev room := yard 8
abbrev rearLot := J ×ˢ room

/-- A leg to read before the first winding. -/
structure Spur (i k : ℕ) (t : 𝓡) : Prop where
  before : t ∉ J
  seek : i ≤ k
  leg : k ≤ t2.m
  patch : t ∈ passage.patch i k ∩ Sloop.half
  piece : t ∈ Sloop.piece k
  depth (l) : d₂ l k t = d₂ l i t
  band : k < t2.m → t ∈ (LaunchDepth.Track.pairBand t2) k

/-- Read each ride from actual Euler geometry. On J, access the canonical
motion directly; any other time on a ride, read it from a short patch.
In the rough case the leg patch (or J) is read through relabeling. -/
class Manifest : Prop where
  euler (r : Ride) : MovingDomain.Euler r.dom r.core r.y (recv r.atm r.y) 0
  cage (r : Ride) : ∀ p ∈ r.dom, ‖r.y p‖ ≤ 1

  cauchy (r : Ride) : ∀ p ∈ r.dom,
    MovingDomain.curlY r.y (MovingDomain.dot r.y) p = MovingDomain.frame r.y p *ᵥ r.b p.2
  wick (σ x) : brand σ x ≠ 0 → x ∈ WindingPlacement.lanes true

  rear (r : Ride) :
    EqOn r.y (VV.relabel (r.q t2.m) (canon r.σ)) rearLot

  seek {i t} : i ≤ t2.m → t ∈ (LaunchDepth.Track.screen t2) i → t ∉ J → ∃ k, Spur i k t
  read {r : Ride} {t k} : Spur r.i k t → ∀ x, (t, x) ∈ r.dom →
    r.y =ᶠ[𝓝 (t, x)] VV.relabel (r.q k) (row r.σ k)

/-!
## Offers on clearance slices

Local prices used both in the early part, where our geometry comes
from short patches, and in the suffix, where it comes from comparison
with EP and a shear calculation. Keeping both prices in this form
lets us use the same Taylor and buffer arguments throughout.

The prices are *inputs* for pricing movement, not pair assertions.
In particular these can vary by label (important on passive labels
with their larger bills in the dip).

-/

/-- Horizontal scanning width for infinitesimal frame prices. -/
abbrev scan := boost (-0.091)

abbrev chits := boost 0.886

/-- Split-frame pricing. Small compared with K budgets; better still
relative to inverse for the horizontal component, relative to
vertical-inverse for the vertical. -/
structure SplitFee (F : AsymptoticMatrix3) (d : ℝ) : Prop where
  side : ‖F * H‖ ≤ chits / d
  reach : ‖F * V‖ ≤ chits * d ^ 2
  inverse : ‖F⁻¹‖ ≤ chits * d
  side_pair : ‖F * H‖ * ‖F⁻¹‖ ≤ chits
  reach_pair : ‖F * V‖ * ‖V * F⁻¹‖ ≤ chits
  shear : ‖F * H‖ * ‖V * F⁻¹‖ ≤ big 799

/-- We price the slice via a whole-room chart, even if the domain is
smaller. This will let us use the full buffer for movement. -/
structure Panel (r : Ride) (t : 𝓡) (Z : Pose) : Prop where
  reads : ∀ x, (t, x) ∈ r.dom → r.y =ᶠ[𝓝 (t, x)] Z
  place : MovingDomain.Place room (MovingDomain.freeze Z t)
  pays : ∀ x ∈ room, SplitFee (MovingDomain.frame Z (t, x)) (depth r.i t)
  offers : ∀ x ∈ room, Written Z (t, x) scan (r.sight t)

/-- Horizontal frame and rate prices. -/
structure Heads (d c : ℝ) (p : LeadingFrame.Pose) : Prop where
  size : ‖p.1 * H‖ ≤ c / d
  rate : ‖p.2 * H‖ ≤ c / d

/-- Heads plus lower bound on the cross product of horizontal columns. -/
structure Loom (d c : ℝ) (p : LeadingFrame.Pose) : Prop extends Heads d c p where
  wedge : 1 ≤ ‖Geo.wedge p.1‖ * d ^ 2 * c

/-- Heads plus vertical size (without rate) at a taller price. -/
structure Blade (d c : ℝ) (p : LeadingFrame.Pose) : Prop extends Heads d c p where
  vert : ‖p.1 * V‖ ≤ c * tall d / d

abbrev bladePrice := big 350.1
abbrev deepPrice := small 208.7

/-- All three kinds of prices. -/
structure Face (d c : ℝ) (p : LeadingFrame.Pose) : Prop extends Blade d c p, Loom d c p

/-- A frame arc and temporal change, with sharp horizontal rate price. -/
structure Cover (d c : ℝ) (f : LeadingFrame.Path) : Prop where
  frame : MovingDomain.HasLineExtensionBound MovingDomain.solo (fun t => (f t).1)
  speed : MovingDomain.HasLineExtensionBound MovingDomain.solo (fun t => (f t).2)
  rate : Fare (fun t => (f t).2 * H) (c / d)

variable [Charts]

def Ride.chart (r : Ride) := Charts.raw r.σ

/-- Bills due on one slice. -/
structure Offer (r : Ride) (t : 𝓡) : Prop where
  panel : ∃ Z, Panel r t Z
  large : ∀ x, (t, x) ∈ r.dom → (x ∈ WindingPlacement.active ∨ r ≠ .rough ∧ t ∈ J) →
    Written r.y (t, x) fineX (r.height t)

  redFace : ∀ x ∈ red, Face (dipped r.i t) bladePrice (Geo.reel r.y (t, x))
  low : deep r.i t → ∀ x ∈ red, Face (dipped r.i t) deepPrice (Geo.reel r.y (t, x))
  arc : ¬ deep r.i t → ∀ x ∈ red, ∀ w ∈ Launch.Strip.dial.width t,
    Cover (dipped r.i t) bladePrice (LeadingFrame.ray (path r.y x) t w)

  prior : t ≤ dipEnd → ∀ x ∈ red, Cheap (dipped r.i t) (MovingDomain.frame r.y (t, x))

  anchor : ∀ x, (t, x) ∈ r.dom → LateAnchor t x →
    Cheap (depth r.i t) (anchored r.y r.chart (t, x))

variable [RP.BannerID]

abbrev turnFee := (big 354)⁻¹

/-- Horizontal and vertical frame-column changes
at the P-parallel caps. -/
def Sidereal (t : 𝓡) : Prop :=
  ∀ x ∈ red, ∀ y ∈ red, y - x ∈ step (vega ^ 4) → ∀ σ τ,
    turned ((RP.banner.theta y + τ) - (RP.banner.theta x + σ)) →
    Blade (dipped nodeV t) turnFee
      (Geo.reel (rawPose τ) (t, y) - Geo.reel (rawPose σ) (t, x))

/-- Local evidence for geometry at each slice, on all rides. Also gives
chart canvas, legacy and the temporal reboot on all rides.
Taken together, this is the input to the Taylor, buffer, flag,
and weight arguments. -/
class File : Prop where
  canvas (σ) : Canvas (Charts.raw σ)
  offers (r : Ride) : ∀ t ∈ r.clock, Offer r t
  sidereal : ∀ t ∈ (LaunchDepth.Track.screen t2) nodeV, Sidereal t
  legacy (r : Ride) : Atlas.Legacy r.dom r.i r.y
  dawn (r : Ride) : Dawn r.dom r.i r.y

end

/-! ## Reading manifests -/

section
wvariable YardLaws

lemma room_open : OpenRep room := YardLaws.region _

wvariable BufferedCylinder.Day BufferedCylinder.Hall

lemma rear_open : OpenRep rearLot := open_J.prod room_open

end

namespace Ride

variable (r : Ride) {s t : 𝓡} {x : AsymptoticVector3} {z : Point}

omit p in
lemma bare [Rough] (h : r ≠ rough) (k) : r.q k = id := by cases r <;> first | rfl | contradiction

section
wvariable Manifest

lemma move : MovingDomain.Move r.dom r.y := (Manifest.euler r).move
lemma op : OpenRep r.dom := r.move.op
lemma vol (h : z ∈ r.dom) : (MovingDomain.frame r.y z).det = 1 := r.move.vol _ h
lemma trace (h : z ∈ r.dom) : (Geo.strain r.y z).trace = 0 := (Manifest.euler r).div _ h

lemma spin (h : z ∈ r.dom) : LeadingFrame.ω (Geo.reel r.y z) = r.b z.2 :=
  Geo.Fees.spin_eq (r.vol h) (Manifest.cauchy r _ h)

wvariable YardLaws

lemma suffix_eq (h : z ∈ rearLot) :
    r.y =ᶠ[𝓝 z] VV.relabel (r.q t2.m) (canon r.σ) :=
  (Manifest.rear r).eventuallyEq_of_mem (rear_open.isOpen.mem_nhds h)

lemma fare_eq (hr : r ≠ rough) (h : z ∈ rearLot) :
    r.y =ᶠ[𝓝 z] canon r.σ := by
  have g := r.suffix_eq h
  rw [r.bare hr] at g
  exact g

lemma park_eq (σ) (h : z ∈ rearLot) : (park σ).y =ᶠ[𝓝 z] canon σ :=
  (park σ).suffix_eq h

end

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall Act
  Encore Material.Farm LaunchLabels.Address

lemma full_dom : r.dom ⊆ full r.i := by
  cases r with
  | park | rough => exact Subset.rfl
  | raw => exact fun _ h => ⟨h.1, h.2.1⟩

lemma time (h : z ∈ r.dom) : z.1 ∈ r.clock := (r.full_dom h).1
lemma space (h : z ∈ r.dom) : z.2 ∈ room := (r.full_dom h).2

lemma admit (ht : t ∈ r.clock) (hx : x ∈ front) : (t, x) ∈ r.dom := by
  cases r with
  | park | rough => exact ⟨ht, hx.1⟩
  | raw => exact ⟨ht, hx.1, .inr hx.2⟩

lemma admitRed (ht : t ∈ r.clock) (hx : x ∈ red) : (t, x) ∈ r.dom :=
  r.admit ht ⟨hx.1, .inl hx.2⟩

lemma shift_space {y} (hx : (t, x) ∈ r.dom)
    (hy : y ∈ room) (g : x ∈ WindingPlacement.active → y ∈ WindingPlacement.active) :
    (t, y) ∈ r.dom := by
  cases r with
  | park | rough => exact ⟨hx.1, hy⟩
  | raw => exact ⟨hx.1, hy, hx.2.2.imp_right g⟩

wvariable GridOK

lemma park_in (σ) (h : z ∈ rearLot) : z ∈ (park σ).dom :=
  ⟨J_screen le_rfl h.1, h.2⟩

end

wvariable GridOK

lemma bounded : r.i ≤ t2.m := by cases r <;> first | exact nodeV_le | exact le_rfl

lemma launched : nodeV ≤ r.i := by cases r <;> first | exact le_rfl | exact nodeV_le

wvariable HarmonicTransfer.FarApart

section
wvariable Depth₂

lemma heights (t) :
    0 < paperZ ∧ paperZ ≤ r.sight t ∧ r.sight t ≤ r.height t ∧ r.height t ≤ roof := by
  have i : paperZ ≤ r.height t := by
    unfold height
    trop [depth_vega r.bounded r.launched t, one_depth r.bounded t, vega_lo]
  have j : r.height t ≤ roof := min_le_left ..
  refine ⟨by trop [vega_lo], ?_, ?_, j⟩ <;> rw [sight] <;> split <;> first | exact le_rfl | exact i

lemma view (t) : 0 < r.sight t ∧ r.sight t < boost (-1) := by
  constructor <;> trop [r.heights t]

lemma roof_height (t) (h : depth r.i t ≤ boost 0.55) : r.height t = roof :=
  min_eq_left (by trop [h, one_depth r.bounded t])

lemma park_height (σ t) : (park σ).height t = roof :=
  (park σ).roof_height t ((depth_max le_rfl t).trans_eq Depth₂.endR)

end

wvariable LaunchLabels.Address Material.Farm Calendar

lemma same_fibre (ht : t ∈ r.clock) (h : tick t s) (near : ‖s - t‖ < (small 208)⁻¹) :
    MovingDomain.fibre r.dom s = MovingDomain.fibre r.dom t := by
  have hs := h.screen r.bounded ht
  cases r with
  | park | rough =>
    exact ext fun _ => ⟨fun g => ⟨ht, g.2⟩, fun g => ⟨hs, g.2⟩⟩
  | raw =>
    exact (Launch.K.nearby hs ht
      (near.trans_eq (by rw [Era.ε, norm_cpowN, Real.exp_neg]))).1

end Ride

/-! ## Remit for spatial shifts -/

section
variable {x y v : AsymptoticVector3} {a b c d : ℝ} {t : 𝓡}

lemma grid_mono (h : a ≤ c) (k : b ≤ d) : grid t a b ⊆ grid t c d :=
  prod_mono Subset.rfl (WindingPlacement.window_mono h k)

/-- Paying for both the room test and lane tests. -/
def Remit (v : AsymptoticVector3) := ‖v‖ ≤ (big 281)⁻¹ ∧ ‖v 2‖ < boost (-1)

lemma Remit.add (hv : Remit v) : Remit (x + v - x) := by rwa [add_sub_cancel_left]

wvariable HarmonicTransfer.FarApart

lemma remit_window (hv : v ∈ WindingPlacement.window a b) (h : a ≤ (big 281)⁻¹) (k : b < boost (-1)) :
    Remit v := by
  refine ⟨?_, hv.2.trans_lt k⟩
  rw [norm_asymptoticVector3]
  trop [hv.1, hv.2, h, k]

section
wvariable YardLaws

lemma Remit.every (hv : Remit (y - x)) {r} (hx : x ∈ yard r) : y ∈ yard r :=
  YardLaws.stable hx (hv.1.trans (by tfast))

lemma Remit.room (hv : Remit v) (hx : x ∈ room) : x + v ∈ room := hv.add.every hx

end

wvariable GridOK WindingPlacement.ArcOK

lemma Remit.lane (hv : Remit (y - x)) (b) :
    x ∈ WindingPlacement.lanes b → y ∈ WindingPlacement.lanes b :=
  WindingPlacement.ArcOK.lanes_local b (hv.2.trans_le (by rw [GridOK.norm_kappa]; tfast))

wvariable YardLaws

lemma Remit.front (hv : Remit (y - x)) (hx : x ∈ front) : y ∈ front :=
  ⟨hv.every hx.1, hx.2.imp (hv.lane false) (hv.lane true)⟩

lemma Remit.red (hv : Remit (y - x)) (hx : x ∈ red) : y ∈ red :=
  ⟨hv.every hx.1, hv.lane _ hx.2⟩

variable {r : Ride}

lemma Remit.lift (hv : Remit (y - x)) (hx : (t, x) ∈ r.dom) : (t, y) ∈ r.dom :=
  r.shift_space hx (hv.every (r.space hx))
    (fun h => (hv.front ⟨r.space hx, h⟩).2)

lemma Remit.shift (hv : Remit v) (hx : (t, x) ∈ r.dom) : (t, x + v) ∈ r.dom :=
  hv.add.lift hx

end

/-! ## The writing test -/

lemma grid_freeze {a b c : ℝ} {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {x : AsymptoticVector3} {t} {f : Point → E} (h : JetBound (grid t a b) f (t, x) c) :
    JetBound (WindingPlacement.window a b) (MovingDomain.freeze f t) x c :=
  h.right fun _ hv => ⟨norm_zero.trans_le (breadth_pos _).le, hv⟩

variable {a b c d : ℝ} {Y Z : Pose} {q : Point}

lemma Written.mono (h : Written Y q c d) (l : a ≤ c) (m : b ≤ d) : Written Y q a b :=
  ⟨h.position.mono_set (grid_mono l m), h.velocity.mono_set (grid_mono l m)⟩

lemma Written.congr (h : Written Y q a b) (k : Z =ᶠ[𝓝 q] Y) : Written Z q a b :=
  ⟨h.position.congr k, h.velocity.congr (k.eventuallyEq_nhds.mono (fun _ => MovingDomain.dot_congr))⟩

lemma grid_frame (h : JetBound (grid q.1 a b) Y q c)
    {r : ℝ} (pos : 0 < r) (lo : r ≤ a) (hi : r ≤ b) :
    JetBound (grid q.1 a b) (MovingDomain.frame Y) q (c / r) := by
  refine Geo.jet_frame h pos fun j => ?_
  rw [Prod.smul_mk, smul_zero]
  have e : ‖Geo.rod r • (asymptoticUnitVec j : AsymptoticVector3)‖ = r := by
    rw [norm_smul, norm_asymptoticUnitVec, mul_one, Geo.norm_rod pos]
  exact ⟨norm_zero.trans_le (breadth_pos _).le,
    (norm_hor_le _).trans (e.trans_le lo),
    (norm_le_pi_norm _ _).trans (e.trans_le hi)⟩

section
wvariable HarmonicTransfer.FarApart

lemma Written.look (h : Written Y q a b)
    {r : ℝ} (pos : 0 < r) (lo : r ≤ a) (hi : r ≤ b) :
    JetBound (grid q.1 a b) (Geo.reel Y) q (big 356 / r) :=
  ((grid_frame h.position pos lo hi).prod (grid_frame h.velocity pos lo hi)).mono (by trop [pos])

/-- A unit jet through a fixed temporal width suffices. -/
lemma write (hq : q.1 ∈ hours) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : JetBound ({s | ‖s‖ ≤ (big 356)⁻¹} ×ˢ WindingPlacement.window a b) Y q 1) :
      Written Y q a b := by
  have sub : grid q.1 a b ⊆ _ :=
    prod_mono (show {s | ‖s‖ ≤ breadth q.1} ⊆ {s : 𝓡 | ‖s‖ ≤ (big 356)⁻¹} from
      fun _ e => le_trans e (breadth_bound hq)) Subset.rfl
  have pos : 0 < (big 356)⁻¹ := by tfast
  refine ⟨h.mono_set sub, ?_⟩
  unfold MovingDomain.dot
  refine (((Geo.jet_dirDerivWithin h pos ?_).mono_set sub).mono ?_)
  · constructor
    · simpa using (Geo.norm_rod pos).le
    · simpa using WindingPlacement.window_zero ha hb
  · simp

end

section
omit p
variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {x y v : AsymptoticVector3}

/-- Unshrinking a window by a positive real ratio. -/
lemma window_expand {r} (p : 0 < r) (hv : v ∈ WindingPlacement.window (r * a) (r * b)) :
    ∃ s : 𝓡, ∃ u ∈ WindingPlacement.window a b, ‖s‖ = r ∧ s • u = v := by
  obtain ⟨s, rfl⟩ := NormSurj.exists_eq (K := 𝓡) p
  refine ⟨s, s⁻¹ • v, WindingPlacement.window_smul hv ?_ ?_,
    rfl, smul_inv_smul₀ (norm_pos_iff.mp p) _⟩ <;>
    rw [norm_inv, inv_mul_cancel_left₀ p.ne']

/-- Movement inside a window. Price on open discs only. -/
lemma window_segment {S : Set AsymptoticVector3} {f : AsymptoticVector3 → E}
    (hf : RegularOn f S) (op : IsOpen S)
    (jet : ∀ y ∈ S, JetBound (WindingPlacement.window a b) f y c)
    (price : ∀ u ∈ WindingPlacement.window a b, ∀ z : 𝓡, ‖z‖ < 1 →
      x + z • u ∈ S ∧ ‖f (x + z • u)‖ ≤ d)
    {r : ℝ} (pos : 0 < r) (sm : r < 1)
    (hv : y - x ∈ WindingPlacement.window (r * a) (r * b)) :
    ‖f y - f x‖ ≤ r * d := by
  obtain ⟨s, u, h, rfl, e⟩ := window_expand pos hv
  have : CompleteSpace E := ModelVectorSpace.complete
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have g := BDisc.of_cjet_line op hf jet h (fun z hz => (price u h z hz).1)
  have k : BDisc (fun z : 𝓡 => f (x + z • u)) d :=
    ⟨g.tate, fun hz => (price u h _ hz).2⟩
  simpa [e] using k.norm_sub_le sm (y := 0) (by simp)

end

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
