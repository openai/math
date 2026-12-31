module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathCourseRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSchedule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core

/-!
# Through-ray optics — data

Rays in the two outward chambers, shot from proper-time vertices in one chamber,
and viewed also through the other. We give the explicit coordinates used for
carrier phases, ray travel, and matching at vertices. Compare V.K1–3, I1;
here with the conventions of PRS III. We combine the two charts of a through-ray,
adopt proper-time labels, and set up for zooming separately at each packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Set Stab.Port Stab.Laser.Ray EAlg
open scoped Matrix

/-- Data for rays. Echoes have their own IDs, so e.g. the lanes will be indexed
by all the active IDs. -/
structure Way where
  ticks : ℕ
  g : Cyl.Fabric
  has : UnitID → Prop
  node : UnitID → Node
  w : UnitID → ℝ

/-- Age, measured from the start of the packet's slot. Both chambers. -/
def UnitID.age (i : UnitID) (t : ℝ) := t - Cyl.shift i.slot

namespace Way

variable (W : Way)

def period : ℝ := Cyl.shift W.ticks

/-- Length unit for diamonds, in local chart units. -/
def L : ℝ := 0.001

def maxT : ℝ := 16 * L

def tw : ℝ := L / 100000

/-- Chamber metric, outward convention. -/
def met (b : Bool) : Bichar.Met := gout b W.g

def field : Set (V 4) := {x | rad (sp x) < 0.138}

def base (b : Bool) (x : V 4) : Ten ℝ := Reduced.encode (W.met b x)

section Origin
variable (i : UnitID)

/-- Zoom length. -/
def ζ : ℝ := W.w i ^ 2

def event : V 4 := (W.node i).event

def time : ℝ := (W.node i).time

def center : ℝ → V 4 := (W.node i).center (W.met i.origin)

/-- Time of a vertex, in terms of the proper-time label. -/
def clock : ℝ → ℝ := (W.node i).stamp (W.met i.origin)

/-- Zoom label → physical label. -/
def relabel (l : Label) : Label := (W.ζ i * l.1, l.2)

/-- Physical label → zoom label. -/
def zoomLabel (l : Label) : Label := (l.1 / W.ζ i, l.2)

def size (l : Label) : ℝ := (l.1 / W.ζ i / tw) ^ 2 + (rad l.2 / W.w i) ^ 2

def labels : Set Label := {l | W.size i l < 16}

def spot : Label → Sky := (W.node i).spot (W.met i.origin)

end Origin

section ByChamber

variable (b : Bool)

section
variable (i : UnitID)

/-- Sky in chamber `b` at lane coordinates. Spatial covector convention
always uses past-raising with respect to this (outward-time) chart. -/
def sky (l : Label) (t : ℝ) : Sky :=
  Flight.sky W.g i.origin b (W.spot i l) t

def place (l : Label) (t : ℝ) : V 4 :=
  tx t (sp (W.sky b i l t).1)

def map (y : V 4) : V 4 := W.place b i (Label.unpack y) (y 0)

def reach (l : Label) (r : ℝ) : ℝ :=
  Flight.cross W.g i.origin b (W.spot i l) r

def start (l : Label) : ℝ := W.reach b i l 0.138

def rim (l : Label) : ℝ := W.reach b i l 0.125

/-- Common time in the sleeve (regardless of label). -/
def kick : ℝ := W.reach b i 0 0.137

/-- In the chamber field, with valid label, excluding the vertex. -/
structure Pass (l : Label) (t : ℝ) : Prop where
  has : W.has i
  small : l ∈ W.labels i
  after : W.start b i l < t
  off : b = i.origin → t ≠ W.clock i l.1

/-- Event on a lane. -/
structure On (l : Label) (x : V 4) : Prop extends W.Pass b i l (x 0) where
  eq : W.place b i l (x 0) = x

/-- Outgoing piece (`false` as a proposition in the chamber away from the vertex). -/
def Out (l : Label) (t : ℝ) : Prop := b = i.origin ∧ W.clock i l.1 < t

end

def lanes : Set (V 4) := {x | ∃ i l, W.On b i l x}

def index (x : V 4) : UnitID := Classical.epsilon fun i => ∃ l, W.On b i l x

def label (x : V 4) : Label := Classical.epsilon fun l => ∃ i, W.On b i l x

def inv (x : V 4) : V 4 := (W.label b x).pack (x 0)

/-- Proper-time phase. -/
def proper (x : V 4) : ℝ := (W.label b x).1

/-- Fast phase in zoom units. -/
def phase (x : V 4) : ℝ := W.proper b x / W.ζ (W.index b x)

def k : V 4 → V 4 := grad (W.proper b)

/-- Future in the origin chamber, reversed away. -/
def nullVec (x : V 4) : V 4 := -((W.met b x)⁻¹ *ᵥ W.k b x)

def velocity (x : V 4) : V 4 := (W.nullVec b x 0)⁻¹ • W.nullVec b x

def vol (x : V 4) : ℝ := Real.sqrt |(W.met b x).det|

/-- Density factor from a constant flux per ray label. Normalized at the vertex.
Uses the Jacobian from (chamber time, label) to chamber spacetime.
The exponential compensates for the use of the chamber metric. -/
def flux (x : V 4) : ℝ :=
  let i := W.index b x
  Real.exp (2 * (W.clock i (W.proper b x) - x 0)) /
    (W.vol b x * |W.nullVec b x 0| * |(jacmat (W.map b i) (W.inv b x)).det|)

def current (x : V 4) : V 4 :=
  (Real.exp (2 * x 0) * W.vol b x * W.flux b x) • W.nullVec b x

end ByChamber

section SingleChamber
variable (i : UnitID)

/-- Emission in the origin chamber, on the outgoing piece. -/
def emission (Z : Label → ℝ) (x : V 4) : Ten ℝ :=
  open scoped Classical in
  let b := i.origin
  let l := W.label b x
  if W.On b i l x ∧ W.clock i l.1 < x 0 then
    (W.flux b x * Z l) • Reduced.emit (W.base b x) (W.k b x)
  else 0

/-- The vertex chart: proper-axis time and spatial coordinates in the
moving frame, both in zoom units → physical chamber coordinates. -/
def chart (z : V 4) : V 4 :=
  (W.node i).place (W.met i.origin) (W.ζ i • z)

def loc (x : V 4) : V 4 :=
  (W.ζ i)⁻¹ • (W.node i).locate (W.met i.origin) x

def stamp (s : ℝ) : ℝ := W.clock i (W.ζ i * s)

def diamond (T : ℝ) : Set (V 4) := W.chart i '' dia T

def hole : Set (V 4) := W.chart i '' {z | |z 0| ≤ L ∧ rad (sp z) ≤ 2 * L}

def cut (h : Half) : ℝ := W.stamp i (h.sign * L)

def seam (h : Half) : ℝ := W.stamp i (h.sign * (2 * L))

def basisMatrix (G : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun i j =>
    Fin.cases (sliceNormal G i)
      (fun j' => tx 0 (fun i' => Node.base G i' j') i) j

/-- Orthonormal basis at packet center without the sky rotation. -/
def basis : Mat 4 4 := basisMatrix (W.met i.origin (W.event i))

def span : ℝ := W.ζ i * W.basis i 0 0

/-- Zoom-frame time. -/
def zoomTime (t : ℝ) := (t - W.time i) / W.span i

/-- Zoom-frame time to physical. -/
def blowTime (t : ℝ) := W.time i + W.span i * t

/-- Zoom to physical, affine conversion. -/
def blow (x : V 4) : V 4 := W.event i + W.ζ i • (W.basis i *ᵥ x)

/-- Physical to zoom, affine conversion. -/
def zoom (x : V 4) : V 4 := (W.ζ i)⁻¹ • ((W.basis i)⁻¹ *ᵥ (x - W.event i))

/-- Metric in zoom coordinates, with the length unit changed. Only needed
inside the tile; the truncation helps make zoom data local and echo identically. -/
def zoomG (x : V 4) : Mat 4 4 :=
  if ‖x‖ ≤ 1 then pull (W.met i.origin (W.blow i x)) (W.basis i)
  else eta 4

def zoomBase (x : V 4) : Ten ℝ := Reduced.encode (W.zoomG i x)

def tile : Set (V 4) := {x | ‖W.zoom i x‖ ≤ 1}

end SingleChamber

def exterior (b : Bool) : Set (V 4) :=
  {x ∈ field | ∀ i, W.has i → b = i.origin → x ∉ W.hole i}

/-- Finite-extent data region in the underlying Cartesian space. Includes
ray endpoints and a whole tile around the vertex. -/
def range (i : UnitID) (H : ℝ) : Set (V 4) :=
  putAt i.origin '' W.tile i ∪
  {x | ∃ b l t, W.size i l ≤ 16 ∧ W.start b i l ≤ t ∧ i.age t ≤ H ∧
    putAt b (W.place b i l t) = x}

open scoped Topology in
/-- Germ agreement for one packet, up to finite age. -/
structure Stitch (W' : Way) (i : UnitID) (H : ℝ) : Prop where
  has : W.has i
  has' : W'.has i
  node : W.node i = W'.node i
  width : W.w i = W'.w i
  germ : ∀ x ∈ W.range i H, W.g =ᶠ[𝓝 x] W'.g

def Centered (d : ℝ) : Prop :=
  ∀ i, W.has i → ∀ x ∈ W.tile i, rad (sp x) < d

/-! ## Elementary lemmas -/

lemma L_pos : 0 < L := by norm_num [L]

lemma tw_pos : 0 < tw := by norm_num [tw, L]

variable (b : Bool) (i : UnitID)

@[simp] lemma size_zero : W.size i 0 = 0 := by simp [size]

lemma zero_label : (0 : Label) ∈ W.labels i := by
  show W.size i 0 < 16
  rw [W.size_zero]
  norm_num

@[simp] lemma center_zero : W.center i 0 = W.event i := Node.center_zero ..

@[simp] lemma clock_zero : W.clock i 0 = W.time i := Node.stamp_zero ..

@[simp] lemma stamp_zero : W.stamp i 0 = W.time i := by simp [stamp]

lemma spot_time (l) : (W.spot i l).t = W.clock i l.1 := rfl

@[simp] lemma place_time (l t) : W.place b i l t 0 = t := rfl

lemma sky_t (l t) : (W.sky b i l t).t = t :=
  Flight.sky_t ..

lemma sky_place (l t) : (W.sky b i l t).1 = W.place b i l t := by
  apply Eq.symm
  exact (congrArg (fun s => tx s (sp (W.sky b i l t).1)) (W.sky_t b i l t).symm).trans (tx_sp _)

@[simp] lemma map_pack (l : Label) (t) : W.map b i (l.pack t) = W.place b i l t := by
  rw [map, Label.unpack_pack, Label.pack_time]

@[simp] lemma chart_zero : W.chart i 0 = W.event i := by
  rw [chart, smul_zero, Node.place_zero]
  rfl

lemma chart_time (z) : W.chart i z 0 = W.stamp i (z 0) :=
  (W.node i).time_place _ _

lemma blow_time (X) : W.blow i X 0 = W.blowTime i (X 0) := by
  have e : (W.basis i *ᵥ X) 0 = W.basis i 0 0 * X 0 := by
    simp [basis, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [blow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, blowTime, e, span, mul_assoc]
  rfl

lemma zoomG_in {X} (h : ‖X‖ ≤ 1) :
    W.zoomG i X = pull (W.met i.origin (W.blow i X)) (W.basis i) :=
  ite_eq_left h

lemma diamond_mono {T T'} (h : T ≤ T') : W.diamond i T ⊆ W.diamond i T' :=
  image_mono (dia_mono h)

variable {W b i} {x : V 4} {l : Label} {t : ℝ}

lemma On.lanes (h : W.On b i l x) : x ∈ W.lanes b := ⟨_, _, h⟩

lemma Pass.on (h : W.Pass b i l t) : W.On b i l (W.place b i l t) := ⟨h, rfl⟩

end Way

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
