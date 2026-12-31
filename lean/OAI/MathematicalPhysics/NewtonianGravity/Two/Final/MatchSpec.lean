module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant
public import OAI.MathematicalPhysics.NewtonianGravity.Two.HyperSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Triple
open scoped ContDiff Topology

variable {d : ℕ}

/-- Nondegenerate square derivative. -/
def Regular {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).IsInvertible

def side (recv : Bool) : Side := bif recv then .past else .future

/-! ## To the shore -/

/-- Limiting column followed by change to physical coordinates on
the root cut. -/
def root (P : Plant d) (b : Bool) (x : Loc d) : Loc d :=
  (P.seat b 0).push.eval (x.1, P.limit b x)

/-- Plaque of this map (Y=0), at the reference parameters. -/
def plaque (P : Plant d) (b : Bool) (X : Rn d) : PC d :=
  (root P b (P.p, 0, X)).2

def safe (H : Harbor) (p : Param) (U : Port d) : Prop :=
  H.safe d p.mass (-1/2) (p.1, U)

def shore (b : Bool) (H : Harbor) (p : Param) (U : Port d) :=
  H.shore d (side b) p.mass (-1/2) (p.1, U)

/-- Passage between an epoch cut and a port.
`fee` gives time (negative on receiving) and yaw increment. -/
structure Reaches (C : EpochCut) (b : Bool) (H : Harbor)
    (x : Loc d) (U : Port d) (fee : Pair) : Prop where
  src : C.At x
  dst : safe H x.1 U
  hop : Hop x.1.mass (-1/2) (C.station x) (shore b H x.1 U) fee
  strict : 0 < (side b).time fee.1

/-- Passage starting on a plaque. -/
def Arrives (P : Plant d) (b : Bool) (H : Harbor)
    (X : Rn d) (U : Port d) (fee : Pair) : Prop :=
  ‖X‖ < P.R ∧ Reaches P.cut b H (P.p, plaque P b X) U fee

/-- Planar target. -/
def aim (d : ℕ) (z : Pair) : Center d :=
  Center.pack d (z, 0)

/-- A branch to a port. -/
structure Branch (d : ℕ) where
  tip : Loc d → Port d
  fee : Loc d → Pair

namespace Branch
variable (A : Branch d)

/-- Continuing after a limiting column. -/
def limit (P : Plant d) (b : Bool) (x : Loc d) : Port d :=
  A.tip (root P b x)

/-- A legitimate passage near a cut point. -/
structure Valid (C : EpochCut) (b : Bool) (H : Harbor) (x : Loc d) : Prop where
  reaches : ∀ᶠ y in 𝓝 x, Reaches C b H y (A.tip y) (A.fee y)
  smooth : ContDiffAt ℝ ∞ A.tip x
  cost : ContDiffAt ℝ ∞ A.fee x
  jac : Regular (fun z => A.tip (x.1,z)) x.2

def OnPlaque (P : Plant d) (b : Bool) (H : Harbor) (X : Rn d) : Prop :=
  ‖X‖ < P.R ∧ A.Valid P.cut b H (P.p, plaque P b X)

end Branch

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-- Data of a hyperbolic-end access on either a sending
(`recv = false`) or receiving (`recv = true`) column. -/
structure Access (d : ℕ) where
  recv : Bool
  atom : Atom d
  chart : HyperChart d
  /-- Distinguished narrow coordinate. -/
  X : Rn d

namespace Access

variable {d : ℕ} (a : Access d) (P : Plant d)

/-- True for the outgoing terminal (sending column). -/
def out : Bool := !a.recv

/-- Arrow from the physical coordinates of the root cut. -/
def leave : Arr d := bif a.recv then a.atom.map⁻¹ else a.atom.map

/-- Distinguished point in root units at the plant's reference parameters. -/
def center : Loc d := (P.p, 0, a.X)

/-- Reach the chart cut via limiting column and the atom. -/
def atChart (x : Loc d) : Loc d := a.leave.eval (Match.root P a.recv x)

/-- Readings as a function of (params, (Y,X)) via the limit column. -/
def limit (x : Loc d) : HyperLabel d := a.chart.label (a.atChart P x)

/-- On the plaque at reference parameters, orbital data alone. -/
def orbit (X : Rn d) : OrbitLabel d := (a.limit P (P.p,0,X)).1

/-- Access conditions at the distinguished limiting point. -/
structure Valid : Prop where
  narrow : ‖a.X‖ < P.R
  side : a.chart.side = bif a.recv then .past else .future
  legit : a.atom.Legit
  src : a.atom.src = bif a.recv then a.chart.cut else P.cut
  dst : a.atom.dst = bif a.recv then P.cut else a.chart.cut
  core : (bif a.recv then a.atChart P (a.center P) else Match.root P a.recv (a.center P)) ∈
    interior a.atom.core
  mem : a.atChart P (a.center P) ∈ a.chart.source

/-- Immersion in orbital data. -/
def Regular : Prop :=
  Function.Injective (fderiv ℝ (a.orbit P) a.X)

/-- Readings with one wide coordinate instead of the phase. -/
def split (i : Fin d) (x : Loc d) : HyperLabel d :=
  ((a.limit P x).1, x.2.1 i)

/-- A wide coordinate usable with orbital data to give local coordinates. -/
def Axis (i : Fin d) : Prop :=
  Function.Bijective (fderiv ℝ (fun z => a.split P i (P.p,z)) (0,a.X))

end Access
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Triple
open scoped ContDiff Topology

variable {d : ℕ}

/-! ## Hyperbolic matching -/

/-- Reflect independently across the equator, carrying along an
entire installation and passage. Here this is expressed by inserting
the equatorial reflection in the end-data equation (it preserves spin
and ray longitude). This does nothing in dimension 2. -/
def reflect (d : ℕ) (i : Bool) : Center d →L[ℝ] Center d :=
  bif i then Center.equator d else .id ℝ _

/-- Twist: rotate about the ray. Identity in dimension 2.
In dimension 3, rotate east and north simultaneously on positions
and momenta. -/
def swivel (d : ℕ) (t : ℝ) (c : Center d) : Center d :=
  if d = 2 then c else
    Center.pack d
      (Real.cos t • Center.pair1 d c - Real.sin t • Center.pair2 d c,
       Real.sin t • Center.pair1 d c + Real.cos t • Center.pair2 d c)

/-- Speeds and normalized shape mismatch (zero iff shapes match,
for the last component). Twist the first shape into the second. -/
def gap (i j : Bool) (t : ℝ) (a b : OrbitLabel d) : Pair × Center d :=
  ((a.1,b.1), reflect d j b.2 - swivel d t (reflect d i a.2))

/-- Last equation: in space we set the axial component of binary
angular momentum at the second end to zero (so both are zero on a
match). In the plane the twist is a dummy variable. -/
def axial (j : Bool) (t : ℝ) (b : OrbitLabel d) : ℝ :=
  if d = 2 then t else Center.area d (reflect d j b.2)

def augmented (i j : Bool) (t : ℝ) (a b : OrbitLabel d) : (Pair × Center d) × ℝ :=
  (gap i j t a b, axial j t b)

/-- One end of a hyperbolic match, as an access to an apocenter
chart. In particular `HyperChart.fit` certifies a limiting ellipse
neither rectilinear nor circular. All phases here go by the convention
of that chart. -/
structure HyperEnd (P : Plant d) (s : Split) (b : Bool) (rule : ℝ → ℝ)
    (z : Pair) (η : ℝ) (a : Access d) : Prop where
  valid : a.Valid P
  split : a.chart.cut.split = s
  recv : a.recv = b
  far : a.chart.Far rule
  area : Center.area d (a.orbit P a.X).2 = 0
  close : dist (a.orbit P a.X).2 (aim d z) < η
  immersion : a.Regular P
  smooth : ContDiffAt ℝ 1 (a.limit P) (a.center P)
  jac : Regular (fun t => a.limit P (P.p,t)) (0,a.X)
  axis : ∃ k, a.Axis P k

/-- Matched pair of hyperbolic ends.
`i,j` are independent reflections in space (true = reflect). -/
structure HyperPair (P Q : Plant d) (s r : Split) (b c : Bool) (rule rule' : ℝ → ℝ)
    (w v : ℝ) (z : Pair) (η : ℝ) (i j : Bool) (a a' : Access d) (t : ℝ) : Prop where
  left : HyperEnd P s b rule z η a
  right : HyperEnd Q r c rule' z η a'
  twist : |t| < η
  eqn : augmented i j t (a.orbit P a.X) (a'.orbit Q a'.X) = (((w,v),0),0)
  fixed : Regular (fun x => gap i j t (a.orbit P x.1) (a'.orbit Q x.2)) (a.X,a'.X)
  full : Regular (fun x => augmented i j x.2 (a.orbit P x.1.1) (a'.orbit Q x.1.2))
    ((a.X,a'.X),t)

/-- The same passage from the root cut to a wave port works in
all the tests: one branch valid along a connected set containing
the solutions and giving the same orbital labels (speed and
normalized shape) as the chart readings there. Far apocenter cuts
and phase conventions can be chosen separately at each solution. -/
def SamePassage (P : Plant d) (s : Split) (b : Bool)
    (A : Bool → Bool → Access d) : Prop :=
  ∃ H : Harbor, H.IsWave ∧ H.split = s ∧
  ∃ C : Branch d, ∃ K : Set (Rn d), IsPreconnected K ∧
    (∀ x ∈ K, C.OnPlaque P b H x) ∧
    ∀ i j, (A i j).X ∈ K ∧
      ∀ᶠ x in 𝓝 (root P (A i j).recv ((A i j).center P)),
        ((A i j).chart.label ((A i j).leave.eval x)).1 =
          orbitOfPort H.split x.1.mass (C.tip x)

/-- Matched pairs simultaneously for both choices of reflection at
each end. -/
def Paired (P : Plant d) (K : Set ℝ) (ε : ℝ)
    (Q : Plant d) (L : Set ℝ) (δ : ℝ) : Prop :=
  ∀ {s r : Split}, s ≠ .C → r ≠ .C → ∀ {w v}, w ∈ K → v ∈ L →
  ∀ {z : Pair}, ‖z‖ < ε → ‖z‖ < δ → z.2 ≠ 0 → ∀ {η}, 0 < η → ∀ b c rule rule',
  ∃ a a', ∃ t : Bool → Bool → ℝ, SamePassage P s b a ∧ SamePassage Q r c a' ∧
    ∀ i j, HyperPair P Q s r b c rule rule' w v z η i j (a i j) (a' i j) (t i j) ∧
      a (!i) (!j) = a i j ∧ a' (!i) (!j) = a' i j ∧ t (!i) (!j) = -t i j

/-! ## Parabolic matching -/

namespace Branch
variable (A : Branch d) (P : Plant d) (b : Bool)

/-- Limit reading on a plaque. -/
def read (X : Rn d) : Port d :=
  A.limit P b (P.p,0,X)

/-- A particular root wide coordinate to use for phase. -/
def Axis (X : Rn d) (i : Fin d) : Prop :=
  Regular (fun x : PC d =>
    let z := A.limit P b (P.p,x)
    (z.1,z.2.1,x.1 i)) (0,X)

end Branch

/-- Both binding variables and the shape mismatch, at parabolic
windows of the same triple and binary wall (so we can compare
shapes without rescaling). -/
def seam (a b : Port d) : Pair × Center d :=
  ((a.2.1,b.2.1), b.1 - a.1)

/-- One end at a parabolic seam. -/
structure ParaEnd (P : Plant d) (b : Bool) (H : Harbor) (A : Branch d) (X : Rn d) : Prop where
  valid : A.OnPlaque P b H X
  smooth : ContDiffAt ℝ 1 (A.limit P b) (P.p,0,X)
  jac : Regular (fun t => A.limit P b (P.p,t)) (0,X)
  axis : ∃ k, A.Axis P b X k

/-- Pair at the common parabolic port. -/
structure ParaPair (P : Plant d) (s : Split) (η : ℝ)
    (H : Harbor) (A B : Branch d) (x y : Rn d) : Prop where
  port : H.IsPara
  split : H.split = s
  send : ParaEnd P false H A x
  recv : ParaEnd P true H B y
  eqn : seam (A.read P false x) (B.read P true y) = 0
  fixed : Regular (fun z => seam (A.read P false z.1) (B.read P true z.2)) (x,y)
  /-- The limiting ellipses are nonrectilinear and noncircular;
  rays within latitude tolerance. The two centers coincide by `eqn`. -/
  admissible :
    let z := (A.read P false x).1
    let p := ‖(Geographic.stereo z).2‖
    0 < p ∧ p < s.k P.p.mass ∧ |Real.arcsin (Center.area d z / P.p.1)| < η

/-! ## Richness

To organize the assertion "any two of these installations can be
paired", give a sufficient source property (`Source`), require this
of each, and require pairing against *any* such source.

The source property encodes the key geometric tool of §Match.
With one column and one terminal window fixed, we can shoot small
disks through the window, parametrized by scalar and tangential
variables. The scalar (port binding/action) is exact; at fixed scalar
we get the prescribed tangent behavior in a blow-up.
-/

-- Definitionally the same as `Density.Half`.
/-- `Tang 2` reduces to the scalars; `Tang 3` to a pair. -/
abbrev Tang (d : ℕ) :=
  ((Nat.casesOn d ⟨ℝ⟩ fun d =>
     Nat.casesOn d ⟨ℝ⟩ fun d =>
     Nat.casesOn d ⟨ℝ⟩ fun _ => ⟨Pair⟩) : Center.Rep).carrier

/-- Prescribe a line in each pair. -/
def line (d : ℕ) (e n : Pair) : Tang d →L[ℝ] Center d :=
  let mk (x : Pair) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  match d with
  | 2 => mk e
  | 3 => (mk e).prodMap (mk n)
  | _ => 0

def zoom (i : ℕ) : ℝ := Real.exp (-(i : ℝ) / 2)

/-- A shot (disk with scalar coordinate expressed as a raw port
binding/action). -/
structure Shot (d : ℕ) where
  x : ℝ × Tang d → Rn d
  tip : ℝ × Tang d → Port d
  fee : ℝ × Tang d → Pair

structure Shot.Valid (S : Shot d) (P : Plant d) (b : Bool)
    (H : Harbor) (u : ℝ × Tang d) : Prop where
  narrow : ContDiffAt ℝ 1 S.x u
  reading : ContDiffAt ℝ 1 S.tip u
  cost : ContinuousAt S.fee u
  through : ∀ᶠ v in 𝓝 u,
    Arrives P b H (S.x v) (S.tip v) (S.fee v) ∧ (S.tip v).2.1 = v.1

/-- Small disks aiming at a center with a prescribed tangent profile. -/
structure Shots (P : Plant d) (b : Bool) (H : Harbor) (w : ℝ) (c : Center d)
    (L : Tang d →L[ℝ] Center d) (S : ℕ → Shot d) : Prop where
  valid : ∀ᶠ z in atTop ×ˢ 𝓝 0, (S z.1).Valid P b H (w,z.2)
  converges : CConv 1 atTop 0 (fun i u => (zoom i)⁻¹ • (((S i).tip (w,u)).1 - c)) L

/-- Shootable from either column. -/
def Target (P : Plant d) (H : Harbor) (w : ℝ) (c : Center d) : Prop :=
  ∀ {e n : Pair}, e ≠ 0 → n ≠ 0 → ∀ b, ∃ S, Shots P b H w c (line d e n) S

/-- Local regularity of the plaques. -/
structure RootOK (P : Plant d) : Prop where
  params : P.p.Valid
  smooth (b) {X} : ‖X‖ < P.R → ContDiffAt ℝ 1 (root P b) (P.p,0,X)
  jac (b) {X} : ‖X‖ < P.R → Regular (fun x => (root P b (P.p,x)).2) (0,X)
  cut (b) {X} : ‖X‖ < P.R → P.cut.At (P.p, plaque P b X)

/-- Have access to suitable tangencies in each of the required
hyperbolic windows. -/
structure Source (P : Plant d) (K : Set ℝ) (ε : ℝ) : Prop where
  rootOK : RootOK P
  speed : K ⊆ Ioi 0
  target : ∀ {s : Split}, s ≠ .C → ∀ {w}, w ∈ K →
    ∀ {z : Pair}, ‖z‖ < ε → z.2 ≠ 0 →
    ∃ H : Harbor, H.IsWave ∧ H.split = s ∧
      let L := endAction s P.p.mass w
      Target P H L (Center.scaleP d L (aim d z))

/-- Richness of a plant: amplitude of the target window and
existence of both kinds of matches (see `Rich.paired`). -/
structure Rich (P : Plant d) (K : Set ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  para : ∀ {s : Split}, s ≠ .C → ∀ {η}, 0 < η → ∃ H A B x y, ParaPair P s η H A B x y
  source : Source P K ε
  hyper : ∀ {Q L δ}, Source Q L δ → Paired P K ε Q L δ

variable {P Q : Plant d} {K L : Set ℝ} {ε δ : ℝ}

theorem Rich.paired (h : Rich P K ε) (g : Rich Q L δ) :
    Paired P K ε Q L δ :=
  h.hyper g.source

/-- In particular, one sufficiently close hyperbolic match at
chosen reflections, transferring exactly also to their simultaneous
flip. -/
theorem Rich.single (h : Rich P K ε) (g : Rich Q L δ)
    {s r : Split} (hs : s ≠ .C) (hr : r ≠ .C) {w v} (hw : w ∈ K) (hv : v ∈ L)
    {z : Pair} (hz : ‖z‖ < ε) (hz' : ‖z‖ < δ) (hz₂ : z.2 ≠ 0) {η} (hη : 0 < η)
    (b c rule rule' i j) :
    ∃ a a' t, HyperPair P Q s r b c rule rule' w v z η i j a a' t ∧
      HyperPair P Q s r b c rule rule' w v z η (!i) (!j) a a' (-t) := by
  obtain ⟨a, a', t, -, -, f⟩ := h.paired g hs hr hw hv hz hz' hz₂ hη b c rule rule'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := f i j
  exact ⟨_, _, _, h₁, h₂ ▸ h₃ ▸ h₄ ▸ (f (!i) (!j)).1⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Symp
open scoped ContDiff Topology

variable {d : ℕ}

/-- Properties of a branch valid on a plaque. -/
structure Branch.Facts (A : Branch d) (P : Plant d) (k : ℕ)
    (b : Bool) (H : Harbor) (X : Rn d) : Prop where
  smooth : ContDiffAt ℝ (k+1) (A.limit P b) (P.p,0,X)
  jac : Regular (fun z => A.limit P b (P.p,z)) (0,X)
  preserves : ∀ᶠ y : Param × Rn d in 𝓝 (P.p,X),
    Preserves (P.χ y.1 • std d) (portForm d)
      (fderiv ℝ (fun z => A.limit P b (y.1,z)) (0,y.2))
  reaches : ∀ᶠ y in 𝓝 (P.p,0,X),
    Reaches P.cut b H (root P b y) (A.limit P b y) (A.fee (root P b y))

/-- Regularity of root readings. On the plaques the scale in the
pullback is `χ`, including at neighboring parameters. -/
structure Roots (P : Plant d) (k : ℕ) : Prop where
  seat (b) : ∀ x ∈ P.patch ×ˢ P.box, P.limit b x ∈ P.disk ∧
    (P.seat b 0).push.Reg (P.gauge 0) (epochPrim d) (x.1,P.limit b x) ∧
    P.cut.At (root P b x)
  smooth (b) : ∀ x ∈ P.patch ×ˢ P.box, ContDiffAt ℝ (k+1) (root P b) x
  jac (b) : ∀ p ∈ P.patch, ∀ X, ‖X‖ ≤ P.R →
    Regular (fun z => (root P b (p,z)).2) (0,X)
  preserves (b) : ∀ p ∈ P.patch, ∀ X, ‖X‖ ≤ P.R →
    Preserves (P.χ p • std d) (std d)
      (fderiv ℝ (fun z => (root P b (p,z)).2) (0,X))
  base : RootOK P
  branch : ∀ {A : Branch d} {b H X}, A.OnPlaque P b H X → A.Facts P k b H X
  accessSmooth {a : Access d} : a.Valid P →
    ContDiffAt ℝ (k+1) (a.limit P) (a.center P)
  accessJac {a : Access d} : a.Valid P →
    Regular (fun z => a.limit P (P.p,z)) (0,a.X)
  accessAxis {a : Access d} : a.Valid P → a.Regular P → ∃ i, a.Axis P i

def RootSpec : Prop :=
  ∀ {d} (_ : d = 2 ∨ d = 3) {P : Plant d} {k N C}, P.Valid k N C → Roots P k

/-! ## Stable- or unstable-manifold crossing -/

/-- Given a half-dimensional test at a planar target of the
main seam, transverse in a pair of chosen lines, we can shoot an
actual passage so the column plaque hits the test transversely. -/
def Hits (P : Plant d) (H : Harbor) (r : ℝ) : Prop :=
  ∀ b {c : Center d}, ‖c‖ < r → Center.pair2 d c = 0 →
  ∀ {f : Center d → Tang d}, f c = 0 → ContDiffAt ℝ 1 f c →
  ∀ {e n : Pair}, e ≠ 0 → n ≠ 0 →
  ((fderiv ℝ f c).comp (line d e n)).IsInvertible →
  ∀ U ∈ 𝓝 c, ∃ (A : Branch d) (X : Rn d),
    A.OnPlaque P b H X ∧
    (A.read P b X).1 ∈ U ∧ (A.read P b X).2.1 = 0 ∧ f (A.read P b X).1 = 0 ∧
    Regular (fun x => ((A.read P b x).2.1, f (A.read P b x).1)) X

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
