module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineAuroraJar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession

/-!
# Transactions at the choke

Carrier waveform ↔ compact transaction in Penrose variables. First,
the vocabulary on the Penrose side. Each transaction at an active node
may need:

* a density or metric at a base frequency (an oscillator-block
  *slot* with no hard keys);
* debt profiles (polarization data on participating rays).

The profiles are fields on a booth: Penrose coordinates leaving out
the axial variable, together with two passive variables. A pod
specifies the node, cell, and a cash digit (axial frequency offset).
Additionally, for a debt profile we specify the ray and digit vector
of that ray.

`Reach` records a seat point in the transaction. This should be
independent of the choice of pocket representative on that seat; we
will be able to move representative while preserving reach.

Compare F.D8–9 and ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine.Aurora
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- Jacobian at pocket point p, before sky slide. -/
def Place.Atlas.paneJac (a : Atlas b) (c : a.Cell) (p : KV 4) : KMat 4 4 :=
  T.Glide.jac (b.ann.pocketChart ∘ (a.lensAt c).port) ((a.lensAt c).back p)

namespace Place.Atlas
open T.Glide

variable (a : Atlas b)

abbrev paneUnit (c : a.Cell) : K := (a.lensAt c).unit b.ann a.lamp

/-- Cost on top of the usual pocket widths. -/
abbrev paneWidth (b : Book) : Fin 4 → ℝ :=
  let e := 10000*b.w
  ![e, e, 2*b.d + e, b.d + e]

structure PaneAt (c : a.Cell) (p : KV 4) : Prop where
  chain : a.paneJac c p =
    T.Glide.jac b.ann.pocketChart p * T.Glide.jac (a.lensAt c).port ((a.lensAt c).back p)
  metric : (a.lensAt c).metric b.ann a.lamp ((a.lensAt c).back p) =
    (a.paneUnit c ^ 2)⁻¹ •
      ((a.paneJac c p)ᵀ * b.ann.gCart (b.ann.pocketChart p) * a.paneJac c p)
  slide_eq (t z : K) :
    a.paneJac c (slide t z p) = AxK.rotM (z*b.ann.pocketUnit/3) * a.paneJac c p
  det_ne : (a.paneJac c p).det ≠ 0
  det_price : Price (8*b.d - 100*b.w) (a.paneJac c p).det
  det_low : Low (8*b.d + 100*b.w) (a.paneJac c p).det
  price : Price (-b.d) (a.paneJac c p)
  inv_price : Price (-(20*b.d)) (a.paneJac c p)⁻¹
  hol : Hol (a.paneJac c) (box (paneWidth b) p)
  hol_inv : Hol (fun q => (a.paneJac c q)⁻¹) (box (paneWidth b) p)
  hol_det : Hol (fun q => |(a.paneJac c q).det|) (box (paneWidth b) p)
  hol_det_inv : Hol (fun q => |(a.paneJac c q).det|⁻¹) (box (paneWidth b) p)

/-- Toolkit on the Penrose to Cartesian Jacobian.
`here` needs no further aperture restriction inside the glass window. -/
structure Pane : Prop where
  here {c p} : p ∈ a.window c → a.PaneAt c p
  lifts : LiftsOn (Function.uncurry a.paneJac) {z | z.2 ∈ a.window z.1}
  unit (c) : 0 < a.paneUnit c
  unit_price (c) : Price (2*b.d - 2*b.w) (a.paneUnit c)
  unit_low (c) : Low (2*b.d + 2*b.w) (a.paneUnit c)
  unit_lifts : Lifts a.paneUnit

end Place.Atlas

namespace Place

/-- Pane geometry, for an approved calendar. -/
class PaneTheory [FrameTheory] : Prop where
  pane [Zoom] {b : Book} {a : Atlas b} {r} {s : Sprite b r} {o tests} :
    a.Record s o tests → Atlas.Pane a

end Place

namespace Engine.Kiln

inductive Form
  | metric
  | density

def Form.toGlass (k : Form) (a : Atlas b) (c : a.Cell) (p : KV 4) (f : KM) : KM :=
  let j := a.paneJac c p
  let unit := (a.lensAt c).unit b.ann a.lamp
  let J : KM := j.map (↑)
  let Ji : KM := (j⁻¹).map (↑)
  match k with
  | .metric => (((unit^2)⁻¹ : K) : KC) • (Jᵀ * f * J)
  | .density => (((|j.det| : K) : KC)) • (Ji * f * Jiᵀ)

def Form.fromGlass (k : Form) (a : Atlas b) (c : a.Cell) (p : KV 4) (f : KM) : KM :=
  let j := a.paneJac c p
  let unit := (a.lensAt c).unit b.ann a.lamp
  let J : KM := j.map (↑)
  let Ji : KM := (j⁻¹).map (↑)
  match k with
  | .metric => ((unit^2 : K) : KC) • (Jiᵀ * f * Ji)
  | .density => (((|j.det|⁻¹ : K) : KC)) • (J * f * Jᵀ)

/-- Debt coordinates. -/
abbrev IOU := Booth → Fin 2 → KC

structure Pod (h : Jar b) where
  n : Node b.page
  c : h.a.Cell
  ζ : K

namespace Pod

variable {h : Jar b} (p : Pod h)

abbrev age : Age := Age.wage p.n.date.val true

abbrev width : ℝ := p.n.date.val + 0.2

abbrev Ready {A R : Type} [Zero A] [Reps A R] [Arcs A] (f : Booth → A) : Prop :=
  h.a.Ready p.c p.n p.width f

abbrev Wax (z : Booth) : Prop := h.a.Wax p.c p.n p.width z

abbrev stem (r : Ray b.page) (x : Chit b.page K) : Stem h.a := (p.c, r, x)

structure Right : Prop where
  pos : 0 < p.n.date.val
  kind : p.n.kind = .loom ∨ p.n.kind = .pair
  works : h.a.works p.c p.n.job
  book : Age.book h.a p.c p.n.job
  ap : Age.Ap b (p.n.date.val + 0.1) (h.a.y p.c)
  int : IntK p.ζ
  wage : Price (-b.dayT p.width) (p.ζ * b.cashUnit)

structure Title (r : Ray b.page) (x : Chit b.page K) : Prop where
  wing : r.node = p.n ∨ ∃ arm, p.n.prev? = some (r, arm)
  visible : r.Visible x
  ne : x ≠ 0
  budget : Budget h.a h.g (p.age.level b) p.n.job x
  bill : Price (-b.dayT p.width) (Slate.cash (r.put x) * b.cashUnit)

/-- Base phase at pocket point k **after** sky slide. -/
def phase (ξ : K) (k : KV 4) : K := h.a.bar p.c p.n.job (p.ζ*b.mz) ξ k

/-- Ray phase (including the offset) after sky slide. -/
def phaseTT (r : Ray b.page) (x : Chit b.page K) (ξ : K) (k : KV 4) : K :=
  p.phase ξ k + h.a.note p.c r x ξ k

/-- Booth coordinates; k **before** sky slide. -/
def atBooth (v : KV 3) (ξ : K) (k : KV 4) : Booth :=
  h.a.booth p.c p.n.job ξ (b.fly v k) (v 2)

/-- Reaching d with pre-slide point k. We should have also the
aperture, shutter and pulse conditions. -/
structure Reach (d : SeatPoint) (ξ : K) (k : KV 4) : Prop where
  beat : h.beat d = ξ
  pos : b.ann.pocketChart k = d.2.2
  win : k ∈ h.a.window p.c
  wax : p.Wax (p.atBooth d.1 ξ k)

def Reaches (d : SeatPoint) : Prop := ∃ ξ k, p.Reach d ξ k

/-- Flipping cash to take conjugates. -/
def turn : Pod h := ⟨p.n, p.c, -p.ζ⟩

end Pod
end Engine.Kiln

/-- Pod of a session. -/
abbrev Session.pod {h : Jar b} (s : Session h.a) (n : Node b.page) : Engine.Kiln.Pod h :=
  ⟨n, s.cell, s.cash⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
