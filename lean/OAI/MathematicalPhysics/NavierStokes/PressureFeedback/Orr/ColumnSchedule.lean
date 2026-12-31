module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-! ## Schedules at one label -/

/-- A fixed sub-power quadrature in [1/2,1] for derivative extrapolation at 0. -/
abbrev twig : Quad := Quad.slope

/-- List of clock rates. -/
structure Beats where
  last : 𝓡
  rate : 𝓡 → 𝓡

def Beats.keys (c : Beats) := irange 0 c.last

namespace Scroll

def signs : StepCount := ⟨2, ofNat_mem _ _, one_le_two⟩
abbrev clocks := signs.prod twig.count

def side (k : 𝓡) := if k = 0 then 1 else (-1 : 𝓡)
def sign (i : 𝓡) := side (twig.count.left i)
def node (i : 𝓡) := twig.node (twig.count.right i)

end Scroll

/-- The slow list uses both signs of all the extrapolation clocks. -/
def slowBeats (l : 𝓡) : Beats where
  last := Scroll.clocks.last
  rate i := Scroll.sign i * (l / Scroll.node i)

def fastCoeff (κ i : 𝓡) := if i = 0 then 1 else if i = 1 then (1 + κ)⁻¹ else -1

/-- The second clock is a little slower than the first; `κ` is positive
infinitesimal but of valuation one. -/
def fastBeats (l κ : 𝓡) : Beats where
  last := 2
  rate i := fastCoeff κ i * l

/-- Horizontal mesh in slope or reciprocal slope. In reciprocal case
the grid zero index has zero mass (rather than an infinite pole). -/
structure Mesh where
  J : 𝓡
  step : 𝓡
  /-- If some ε, use ε minus reciprocal of grid. -/
  bend : Option 𝓡 := none

def Mesh.keys (m : Mesh) := irange (-m.J) m.J

def Mesh.slope (m : Mesh) (j : 𝓡) :=
  match m.bend with
  | none => j * m.step
  | some ε => ε - (j * m.step)⁻¹

def Mesh.width (m : Mesh) (j : 𝓡) :=
  match m.bend with
  | none => m.step
  | some _ => m.step / (j * m.step) ^ 2

/-- Geometry of material frame pre-clock and its physical velocity gradient. -/
structure Seat where
  launch : 𝓡
  frame : 𝓡 → GramTriple
  grad : 𝓡 → AsymptoticMatrix3

namespace Seat

variable (s : Seat)

def shape (t : 𝓡) := (s.frame t).shape
def time (t : 𝓡) := PlaneKinematics.Shape.clock s.shape s.launch t

/-- First column unit vector. -/
def X (t : 𝓡) := (s.frame t).q⁻¹ • (s.frame t).X

/-- Orthogonal partner unit vector, oriented towards the second column. -/
def N (t : 𝓡) :=
  ((s.frame t).Ω / (s.frame t).D) • ((s.frame t).d ⨯₃ s.X t)

/-- Read the column (NN and XN). -/
def read (t : 𝓡) (U : AsymptoticMatrix3) : 𝓡 × 𝓡 :=
  (s.N t ⬝ᵥ (U *ᵥ s.N t), s.X t ⬝ᵥ (U *ᵥ s.N t))

/-- Assemble a plane stress from column and trace. -/
def tensor (t : 𝓡) (col : 𝓡 × 𝓡) (tr : 𝓡) : AsymptoticMatrix3 :=
  col.1 • vecMulVec (s.N t) (s.N t) +
  col.2 • (vecMulVec (s.X t) (s.N t) + vecMulVec (s.N t) (s.X t)) +
  (tr - col.1) • vecMulVec (s.X t) (s.X t)

/-- Normalized trace source of a column (fill at zero trace). -/
def duct (t : 𝓡) (col : 𝓡 × 𝓡) :=
  -2 * ((s.grad t)ᵀ * s.tensor t col 0).trace / (s.shape t).Q

/-- Energy completion of the column from initial trace. -/
def fill (start : 𝓡) (col : 𝓡 → 𝓡 × 𝓡) (init : 𝓡) (t : 𝓡) :=
  s.tensor t (col t) ((s.shape t).Q * (init / (s.shape start).Q +
    intervalIntegral start t fun u => s.duct u (col u)))

def peak (L t : 𝓡) := (s.shape t).η + L * s.time t

/-- Column and trace kernel normalized as in (RO1). -/
def kernel (L p t : 𝓡) : (𝓡 × 𝓡) × 𝓡 :=
  let r := (s.shape t).r
  let e := s.peak L t - p
  let h := e ^ 2 + r ^ 2
  ((s.shape t).Q / h ^ 2) • ((r ^ 2, e * r), h)

/-- One normalized probe contribution after passing the clock. -/
def probe (L p : 𝓡) :=
  s.fill s.launch (fun t => (s.kernel L p t).1) (s.kernel L p s.launch).2

/-- Sum probe contributions with a density function of clock index
and slope (not grid index). -/
def deliver (m : Mesh) (c : Beats) (density : 𝓡 → 𝓡 → 𝓡) (t : 𝓡) : AsymptoticMatrix3 :=
  isum 0 c.last fun i => isum (-m.J) m.J fun j =>
    (m.width j * density i (m.slope j)) • s.probe (c.rate i) (m.slope j) t

end Seat

def Seat.Address (s : Seat) (a L p : 𝓡) := (p - s.peak L a) / L

/-- Basic hypotheses on the history. The differential equation
simplifies pricing changes of shape. -/
structure Seat.Good (s : Seat) (D : Set 𝓡) : Prop where
  launch : s.launch ∈ D
  open' : IsOpen D
  ord : D.OrdConnected
  reg : RegularOn s.frame D
  valid : ∀ t ∈ D, (s.frame t).Valid
  evolution : ∀ t ∈ D, dirDerivWithin univ 1 (fun u => (s.frame u).mat) t = s.grad t * (s.frame t).mat
  reg_grad : RegularOn s.grad D

/-- Resolving the real probe recipe by quadrature. `P` is a price on
pole separation and mesh change-of-variables; only slopes inside
the licensed region `licenses i` matter. -/
structure Resolves (D : Set 𝓡) (s : Seat) (m : Mesh) (c : Beats)
    (licenses : 𝓡 → Set 𝓡) (P : ℝ) : Prop where
  one_lt : 1 < P
  step_pos : 0 < m.step
  fine : ‖m.step‖ < P⁻¹ ^ 10
  pole : ∀ i ∈ c.keys, ∀ p ∈ licenses i, ∀ t ∈ D,
    P⁻¹ ≤ max ‖s.peak (c.rate i) t - p‖ ‖(s.shape t).r‖
  reach : ∀ i ∈ c.keys, ∀ p ∈ licenses i, match m.bend with
    | none => |p| ≤ m.J * m.step
    | some ε => P⁻¹ ≤ ‖ε - p‖ ∧ ‖ε - p‖ ≤ P ∧ |(ε - p)⁻¹| ≤ m.J * m.step

/-- Slow planner data. `a` is the start of the prescribed column, `b`
the end of its data (the delivery will be tested a little beyond).
`delay` is a resolution and `reach` a larger distance, measured in
clock time. -/
structure Scroll where
  a : 𝓡
  b : 𝓡
  delay : 𝓡
  reach : 𝓡
  l : 𝓡

namespace Scroll

variable (r : Scroll)

def beats := slowBeats r.l

def licenses (s : Seat) (i : 𝓡) : Set 𝓡 :=
  {p | s.Address r.a (r.beats.rate i) p ∈ Icc 0 (100 * r.reach)}

/-- Slow geometric license. In `regimes`, the first case is the close pole
(moment expansion); far pole (second case) only before activation. -/
structure Stamp (D : Set 𝓡) (s : Seat) (m : Mesh) (P : ℝ) : Prop where
  a : r.a ∈ D
  launch : s.launch ≤ r.a
  b : r.b ∈ D
  end_le : r.a ≤ r.b
  l_pos : 0 < r.l
  reach_pos : 0 < r.reach
  delay_pos : 0 < r.delay
  sizes : ‖r.delay‖ < 1 ∧ 1 ≤ ‖r.reach‖ ∧ 1 ≤ ‖r.l‖
  prices : max (max ‖r.delay‖⁻¹ ‖r.reach‖) ‖r.l‖ ≤ P
  addresses : ∀ t ∈ D, r.a ≤ t → s.time t - s.time r.a ≤ r.reach
  resolves : Resolves D s m r.beats (r.licenses s) P
  regimes : ∀ t ∈ D,
    max ‖(s.shape t).η - (s.shape r.a).η‖ ‖(s.shape t).r‖ < ‖r.l‖ * ‖r.delay‖ ∨
    t < r.a ∧ ∀ i ∈ r.beats.keys, ‖r.l‖ * ‖r.reach‖ <
      max ‖s.peak (r.beats.rate i) t - s.peak (r.beats.rate i) r.a‖ ‖(s.shape t).r‖

end Scroll

/-- Fast planner data. `[a,b]` a buffered window, w the critical width.
The second clock `l/(1+κ)` is slightly slower. `h` is a taller height
for wave extension. -/
structure Chirp where
  a : 𝓡
  b : 𝓡
  l : 𝓡
  κ : 𝓡
  w : 𝓡
  h : 𝓡

namespace Chirp

variable (r : Chirp)

def beats := fastBeats r.l r.κ

def licenses (s : Seat) (i : 𝓡) : Set 𝓡 :=
  {p | s.Address r.a (r.beats.rate i) p ∈ Icc 0 (s.time r.b - s.time r.a)}

/-- `H` old geometry price on the buffered window. -/
structure Stamp (D : Set 𝓡) (s : Seat) (m : Mesh) (P H : ℝ) : Prop where
  a : r.a ∈ D
  launch : s.launch ≤ r.a
  b : r.b ∈ D
  end_lt : r.a < r.b
  l_pos : 0 < r.l
  width_pos : 0 < r.w
  taller_pos : 0 < r.h
  one_lt : 1 < H
  slower : SmallLag r.κ
  higher : ‖r.h‖ < H⁻¹ ^ 1000
  fast : ‖r.w‖ < ‖r.h‖ ^ 4
  prices : max ‖r.w‖⁻¹ ‖r.l‖ ≤ P
  clock_bound : ‖r.l‖ * ‖r.w‖ ≤ H
  /-- Matching sharp width to clock speed (fast pole reaches below axis). -/
  rapid : ∀ t ∈ Icc r.a r.b, 1 - r.κ ≤ (s.shape t).D * r.l * r.w
  resolves : Resolves D s m r.beats (r.licenses s) P
  separated : ∀ t ∈ D, t ∉ Icc r.a r.b →
    ‖(s.shape t).η - (s.shape r.a).η‖ < ‖r.l‖ * H⁻¹ ^ 10 ∨
    ‖r.l‖ * (‖r.h‖ * H ^ 5) < ‖(s.shape t).r‖ ∨
    ∀ i ∈ r.beats.keys, ‖r.l‖ * ‖s.time r.b - s.time r.a‖ <
      ‖s.peak (r.beats.rate i) t - s.peak (r.beats.rate i) r.a‖

end Chirp

/-! ## Schedules with prices -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]

/-- Active geometry. Includes measuring the strain displacement from
an anchor rather than the full second-column cost. -/
structure Light (r : Run X) (a : 𝓡) (s : X → Seat) (H : ℝ) : Prop where
  one_lt : 1 < H
  D : LineExtensionBound r.sheet (fun p => ((s p.2).shape p.1).D) H
  iD : LineExtensionBound r.sheet (fun p => ((s p.2).shape p.1).D⁻¹) H
  Q : LineExtensionBound r.sheet (fun p => ((s p.2).shape p.1).Q) H
  iQ : LineExtensionBound r.sheet (fun p => ((s p.2).shape p.1).Q⁻¹) H
  d : LineExtensionBound r.sheet (fun p => ((s p.2).shape p.1).η - ((s p.2).shape a).η) H
  grad : LineExtensionBound r.sheet (fun p => (s p.2).grad p.1) H
  X_dir : LineExtensionBound r.sheet (fun p => (s p.2).X p.1) H
  N : LineExtensionBound r.sheet (fun p => (s p.2).N p.1) H

/-- Anchor variations. For one clock, we only care about the location
of the peak at the anchor. -/
structure Fiducial (S : Sheet X) (a : 𝓡) (s : X → Seat)
    (L : X → 𝓡) (p : ℝ) : Prop where
  position : HasLineExtensionBound S (fun x => (s x).peak (L x) a)
  shift : Shift S (fun x => (s x).peak (L x) a) p

namespace Scroll

/-- Sufficient conditions on a schedule in the many-label setting.
Active interval includes the tail after the anchoring time `a`. `b`
near the end. For the price estimates, the widths for testing in
time and the width of this remainder must be cheap vs. the delay. -/
structure Green (r : Scroll) (k : Run X) (D : Set 𝓡) (s : X → Seat)
    (m : Mesh) (P H : ℝ) : Prop where
  run : k.Good
  active : k.time.dom ⊆ D
  start : r.a ∈ k.time.dom
  tail : ∀ t ∈ D, r.a ≤ t → t ∈ k.time.dom
  scene : ∀ x ∈ k.land.dom, (s x).Good D
  shape : ∀ x ∈ k.land.dom, r.Stamp D (s x) m P
  old : Light k r.a s H
  widths : ∀ t ∈ k.time.dom, ∀ v ∈ k.time.dir t, ‖v‖ * H < ‖r.delay‖
  rest : ∀ t ∈ D, r.b ≤ t → ‖t - r.b‖ * H < ‖r.delay‖
  lapse : ∀ t ∈ k.time.dom,
    Shift k.land (fun x => ((s x).shape t).Q) (‖r.delay‖ / H)
  here : ∀ i ∈ r.beats.keys,
    Fiducial k.land r.a s (fun _ => r.beats.rate i) (‖r.delay‖ * ‖r.l‖ / H)

end Scroll

/-- A family of chirps (fast clocks). Their basic rate may vary
with the label, the other parameters are fixed. -/
structure Song (X : Type) where
  a : 𝓡
  b : 𝓡
  l : X → 𝓡
  κ : 𝓡
  w : 𝓡
  h : 𝓡

def Song.atLabel (r : Song X) (x : X) : Chirp :=
  ⟨r.a, r.b, r.l x, r.κ, r.w, r.h⟩

namespace Song

/-- Sufficient conditions for a buffered fast window. Now the geometry
must extend cheaply to widths much taller than critical. -/
structure Green (r : Song X) (k : Run X) (D : Set 𝓡) (s : X → Seat)
    (m : Mesh) (P H : ℝ) : Prop where
  run : k.Good
  active : k.time.dom ⊆ D
  start : r.a ∈ k.time.dom
  last : r.b ∈ k.time.dom
  tall : ∀ t ∈ k.time.dom, ∀ v : 𝓡, ‖v‖ ≤ H⁻¹ → v ∈ k.time.dir t
  scene : ∀ x ∈ k.land.dom, (s x).Good D
  shape : ∀ x ∈ k.land.dom, (r.atLabel x).Stamp D (s x) m P H
  old : Light k r.a s H
  lapse : ∀ t ∈ k.time.dom,
    Shift k.land (fun x => ((s x).shape t).Q) (‖r.w‖ / H ^ 100)
  post : ∀ t ∈ k.time.dom,
    Shift k.land (fun x => ((s x).shape t).D) (H⁻¹ ^ 100)
  strain : ∀ t ∈ k.time.dom,
    Shift k.land (fun x => ((s x).shape t).η - ((s x).shape r.a).η)
      (H⁻¹ ^ 100)
  speed : LineExtensionBound k.land r.l (H / ‖r.w‖)
  beat : Shift k.land r.l (H⁻¹ ^ 100)
  here : ∀ i ∈ irange 0 2,
    Fiducial k.land r.a s (fun x => (r.atLabel x).beats.rate i) (H⁻¹ ^ 100)

end Song

/-- Target prescribed column components are pairs of scalars. -/
abbrev Components := 𝓡 × 𝓡

/-- The density fee and its license for a run.
There is no claim on the density off the tested label or index sets.
The slope variable is always continuous, not just a grid index. -/
structure Supply (land : Sheet X) (keys : Set 𝓡)
    (licenses : X → 𝓡 → Set 𝓡) (f : X → 𝓡 → 𝓡 → 𝓡)
    (C : ℝ) : Prop where
  ni : NearlyInternalOn (fun p : X × 𝓡 × 𝓡 => f p.1 p.2.1 p.2.2) (land.dom ×ˢ (keys ×ˢ univ))
  lanes : ∀ i ∈ keys, ∀ p, LineExtensionBound land (fun x => f x i p) C
  license : ∀ x ∈ land.dom, ∀ i ∈ keys, ∀ p ∉ licenses x i, f x i p = 0

namespace Scroll

/-- Density provided to realize a desired column.
`C` is charged to the density, `E` to the realization error. -/
structure Sale (r : Scroll) (k : Run X) (D : Set 𝓡) (s : X → Seat) (m : Mesh)
    (col : 𝓡 × X → Components)
    (f : X → 𝓡 → 𝓡 → 𝓡) (C E : ℝ) : Prop where
  volume : Supply k.land r.beats.keys (fun x => r.licenses (s x)) f C
  silent : ∀ x ∈ k.land.dom, (∀ t ∈ k.time.dom, col (t, x) = 0) → f x = 0
  causal : ∀ x ∈ k.land.dom, ∀ t ∈ D, (∀ u ∈ k.time.dom, u ≤ t → col (u, x) = 0) →
    (s x).deliver m r.beats (f x) t = 0
  error : LineExtensionBound k.sheet (fun p =>
    (s p.2).deliver m r.beats (f p.2) p.1 -
      (s p.2).fill r.a (fun t => col (t, p.2)) 0 p.1) E

end Scroll

namespace Song

/-- Density for exact realization of a crest × column signal. -/
structure Sale (r : Song X) (k : Run X) (D : Set 𝓡) (s : X → Seat) (m : Mesh)
    (e g : 𝓡) (wave : 𝓡 → 𝓡) (amp : 𝓡 × X → Components)
    (f : X → 𝓡 → 𝓡 → 𝓡) (C : ℝ) : Prop where
  volume : Supply k.land (irange 0 2) (fun x => (r.atLabel x).licenses (s x)) f C
  silent : ∀ x ∈ k.land.dom, (∀ t ∈ k.time.dom, amp (t, x) = 0) → f x = 0
  compact : ∀ x ∈ k.land.dom, ∀ t ∈ D, t ∉ Icc e g →
    (s x).deliver m (r.atLabel x).beats (f x) t = 0
  exact : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom,
    (s x).deliver m (r.atLabel x).beats (f x) t =
      (s x).fill r.a (fun t => wave t • amp (t, x)) 0 t

end Song

/-- The resolution factor in the error price can pay even for high old costs.
Dependence on `H` is polynomial. -/
def Scroll.error (r : Scroll) (H R : ℝ) :=
  H ^ 100 * R * ‖r.delay‖

/-- Polynomial cost of the density, independent of mesh volume.
Slow: `R` accounts for column and its derivative. -/
def Scroll.price (r : Scroll) (H R : ℝ) :=
  H ^ 100 * ‖r.l‖ * ‖r.reach‖ * R

def Song.price (r : Song X) (R : ℝ) := R / ‖r.w‖ ^ 100

end

/-! ## Wide bias -/

/-- A starting slope density (before the common factors). -/
structure Vintage where
  density : 𝓡 → 𝓡
  compact : ∀ x, 1 < |x| → density x = 0
  reg : RegularOn density univ
  smooth : ∀ x, JetBound {v | ‖v‖ ≤ 1} density x 1

namespace Vintage

variable (v : Vintage)

def serve (center width p : 𝓡) := v.density ((p - center) / width)

/-- Averaged normalized kernel of a clock (without passing). -/
def cup (c r : 𝓡) : Components × 𝓡 :=
  intervalIntegral (-1) 1 fun p =>
    let e := c - p
    let h := e ^ 2 + r ^ 2
    (v.density p / h ^ 2) • ((r ^ 2, e * r), h)

/-- Real-axis evaluation in slope space. Uses relative shift
`seat.peak - center` only. -/
def cider (s : Seat) (L center width t : 𝓡) : Components × 𝓡 :=
  ((s.shape t).Q / |width|) •
    v.cup ((s.peak L t - center) / width) ((s.shape t).r / width)

/-- Pass through the clock by energy completion. -/
def press (s : Seat) (L center width : 𝓡) : 𝓡 → AsymptoticMatrix3 :=
  s.fill s.launch (fun t => (v.cider s L center width t).1)
    (v.cider s L center width s.launch).2

/-- Hypotheses for grid accuracy; no relative estimates needed.
Here we only use the ordinary mesh. -/
structure Stamp (s : Seat) (L center width : 𝓡)
    (m : Mesh) (D : Set 𝓡) : Prop where
  plain : m.bend = none
  step_pos : 0 < m.step
  reach : |center| + |width| ≤ m.J * m.step
  clearance : ∃ gap : ℝ, ‖m.step‖ < gap ∧ gap ≤ ‖width‖ ∧
    ∀ t ∈ D, ∀ p, |p - center| ≤ |width| →
      gap ≤ max ‖s.peak L t - p‖ ‖(s.shape t).r‖

end Vintage

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
