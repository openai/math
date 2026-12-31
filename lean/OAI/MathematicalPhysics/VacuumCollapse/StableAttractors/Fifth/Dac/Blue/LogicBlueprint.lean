module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicWorkspace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.FactoryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Grating

/-!
# DAC hardware layout (Logic, DAC)

Internal blueprint used by `Logic.Make`. Only static prescriptions;
no reference to placement, tuning or the actual operations.

Logical signal profiles live in their own label coordinates. Routing
is exact on the screens of the central calculation: each socket
participating in this logical computation has a linear frame (logical
to physical labels).

Main parts, from the outside in:

* Pre-smooth cut signal at narrow scale. Feed to one big fanout (`fork`).
* One fork output branches to the wider smoothing (blur), after tilt.
* Other outputs feed one block per grating term; each block computes
  a product. One big sum gate (`join`) adds these, with grating modulations;
  delivered straight at the cut.
* Both smoothers use three axial smoothing steps in series.
* Both monomial computation and thin profile preparation for axial
  smoothing use `Fold`: pointwise multiplication of signals with any
  given frames, including timing synchronization and restoration of prices.
* Leaves of the plan: either routed relay lines (Logic.1) or jobs for
  computing gates (screens, thin bases, axial smoothing), including
  their master pump drives.

Addresses throughout are for the compositional builders
(`Build.seq_all`, `Build.pair`, `Build.par`, `Build.plug`).

Checks: `Routing`, `Checks`, `Static`. Operations: starting at `Supply`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open Relay (dt model)
open Ep (K)

def L (r : Addr) := r.child false
def R (r : Addr) := r.child true

/-- Internal signal socket. -/
def slot {ι : Type} [Encodable ι] (r : Addr) (i : ι) (price : ℝ)
    (thick := false) : Socket where
  id := r.slot i
  zone := .dac
  strong := false
  price := price
  thick := thick

structure End where
  socket : Socket
  /-- Logical to physical labels. -/
  frame : Mat 3
deriving Inhabited

section
open scoped Price
variable [Epoch]

/-- Common tick shift for computing gates (wire delay near b). -/
def δ [Cur] : ℤ :=
  ⌈Ep.b * Real.log K.val / Ep.Δ⌉

/-- Basic logic time (delay near 10^8 s). -/
def D [Cur] : ℤ :=
  Ep.B * 10 ^ 8 * Epoch.num 8000000

/-- To attain gain exponent x: prices add up to delivery price plus this fee. -/
def fee [Cur] (x : ℝ) : ℝ := 1 - Ep.a + Ep.delay δ - x

/-- Multiplicative repetition count in the thin signals. Also
ample for grating power upper bound & resulting time allocations. -/
@[price_unfold] def N : ℕ := Epoch.num 17000000 ^ 2
end

/-! ## Kinematics and calibration basics -/

def unit := Mat.one 3

def linear (A : Mat 3) : Tx := ⟨A, 0, Mat.one 2⟩
def straight : Tx := linear unit

/-- Positive-helicity factor at the collision and subsequent wire. -/
def hue (P : Collision 3) (tx : Tx) : ℂ :=
  tx.coeff .pos * P.coeff (fun _ => .pos) .pos

def screenGain (P : Collision 3) (tx : Tx) : ℂ :=
  hue P tx * P.out.screenCoeff dt

/-- Screen lookup to a leaf, from the outgoing label at the interaction.
After transmission by a linear map `A`, pull by `A⁻¹` then this matrix
to get to the leaf. -/
def spotFrame (P : Collision 3) (j : Fin 3) : Mat 3 :=
  (P.leaf j).proj.mm (P.out.screen dt)

def modelFrame := spotFrame model

/-! ## Relay routes -/

def pullPath (w : ℕ → Mat 3) : ℕ → Mat 3
  | 0 => unit
  | j+1 => (pullPath w j).mm ((modelFrame 0).mm (w j).inv)

/-- Configuring `n` wire transmissions to get the desired label routing. -/
def Joins (F G : Mat 3) (n : ℕ) (w : ℕ → Mat 3) : Prop :=
  (∀ j, (linear (w j)).Ok) ∧ (pullPath w n).mm G = F

def steer (F G : Mat 3) (n : ℕ) : ℕ → Mat 3 :=
  Classical.epsilon (Joins F G n)

def config (A : Mat 3) : Relay.Config where
  P := model
  τ := dt
  tx := linear A
  amp := (screenGain model (linear A))⁻¹

/-- Timed and priced delivery by relay; geometry set to identify
the frames by the linear pull of the central computation.
`extra` allows a final-hop amplification on top of the price change. -/
structure Route where
  region : Addr
  src : End
  dst : End
  ticks : ℤ
  extra : ℝ := 0
deriving Inhabited

def Route.line [Epoch] [Cur] (r : Route) : Relay.Line where
  region := r.region
  input := r.src.socket
  output := r.dst.socket
  ticks := r.ticks
  extra := r.extra
  cfg j := config (steer r.src.frame r.dst.frame (Relay.rounds r.ticks) j)

/-! ## Computing gates -/

/-- Input slot prescription. -/
inductive Feed
  | signal (s : Socket)
  | pump (price : ℝ) (amp : ℂ)
deriving Inhabited

def Feed.driven : Feed → Bool
  | .signal _ => false
  | .pump .. => true

def Feed.amp : Feed → ℂ
  | .signal _ => 1
  | .pump _ z => z

def Feed.socket (id : Addr) : Feed → Socket
  | .signal s => s
  | .pump p _ => { id := id, zone := .bank, strong := false, price := p, thick := false }

/-- Cubic star with pumped and signal inputs. Desired row mismatch
phases (`phase`) and pump amplitudes prescribed; wire tick shift `δ`. -/
structure Job where
  region : Addr
  shape : Far.StarGate 3
  label : Addr → Label
  feed : Addr → Feed
  out : Addr → Socket
  tx : Tx := straight
  phase : Addr → Quad4
  /-- Annotation for pricing: all rows here need the same gain exponent. -/
  targetGain : ℝ
deriving Inhabited

namespace Job
variable (j : Job)

def socket (a : Addr) : Socket :=
  (j.feed a).socket (j.region.slot a)

def target (a : Addr) (x : X 3) : ℂ :=
  (j.feed a).amp * Relay.gaussian x

def pumps : Finset Addr :=
  j.shape.ins.filter (fun a => (j.feed a).driven)

def bankRegion (a : Addr) : Addr :=
  (L j.region).child a

variable [Epoch] [Cur]

def bank (a : Addr) : Layout :=
  Master.layout (j.bankRegion a) (j.socket a) (j.target a)

def gate : Gate where
  addr := R j.region
  zone := .dac
  detect := false
  ins := j.shape.ins
  outs := j.shape.outs
  consumes := j.socket
  emits a := .link (j.out a) δ
  label := j.label
  chirp := j.shape.chirps j.label j.phase
  tx := fun _ => j.tx
  recipe := j.shape.recipe

def layout : Layout :=
  (∑ a ∈ j.pumps, j.bank a) + {j.gate}

end Job

/-- One-row job in fixed geometry. -/
def single (r : Addr) (x y z : Feed) (o : Socket) (ph : Quad4)
    (gain : ℝ) (tx : Tx := straight) : Job where
  region := r
  shape := Relay.shape
  label := Relay.basic.label
  feed := Relay.bundle x (fun i => cond i z y)
  out := fun _ => o
  tx := tx
  phase := fun _ => ph
  targetGain := gain

/-! ## Plan -/

inductive Part
  | route (r : Route)
  | job (j : Job)
deriving Inhabited

/-- Parts one will need during execution. Keep this layer on top of
the bare layout to facilitate pulling out bank validity, programs and
geometry. -/
abbrev Plan := Multiset Part

def Route.plan (r : Route) : Plan := {.route r}
def Job.plan (j : Job) : Plan := {.job j}

section
variable [Epoch] [Cur]

def Part.layout : Part → Layout
  | .route r => r.line.layout
  | .job j => j.layout

def Plan.layout (p : Plan) : Layout :=
  p.bind Part.layout

/-- Basic screen mismatch. -/
def chirp : Quad4 := .screen dt (K.val ^ Ep.χ)

/-- Screen mismatch with lower linear modulation in the output label. -/
def modulate (P : Collision 3) (v : X 3) : Quad4 :=
  .screen dt (K.val ^ Ep.χ) 0 (P.out.proj.tp.mv v)

/-- Final input price for a cubic at prices U,U,_ → 4U with gain exponent x. -/
def high (x : ℝ) : ℝ := 2 * U + fee x

end

/-! ## Product blocks -/

/-- Requested multiplication of signals (price 4U each). Deliver at U.
Input count is a separate parameter (only that many inputs consumed). -/
structure Fold where
  region : Addr
  src : ℕ → End
  dst : End
  ticks : ℤ
deriving Inhabited

namespace Fold
variable (f : Fold)

/-- If just one input. -/
def direct : Route :=
  { region := f.region, src := f.src 0, dst := f.dst, ticks := f.ticks }

-- If n+1 inputs (n ≥ 1):
-- form (recurse on n inputs ‖ last route), product, final route.

variable [Epoch]

def left : Socket := slot (L f.region) false U
def right : Socket := slot (L f.region) true U
def highOut : Socket := slot f.region () (4 * U)

variable [Cur]

def sub (n : ℕ) : Fold where
  region := L (L (L f.region))
  src := f.src
  dst := ⟨f.left, modelFrame 0⟩
  ticks := n * D

def last (n : ℕ) : Route where
  region := R (L (L f.region))
  src := f.src n
  dst := ⟨f.right, modelFrame 1⟩
  ticks := n * D

/-- Binary product at a screen, delivered at price 4U
(inputs at U; output frame identity). -/
def combine : Job :=
  single (R (L f.region)) (.signal f.left) (.signal f.right)
    (.pump (high (Ep.χ / 2)) (star ((screenGain model straight)⁻¹))) f.highOut chirp (Ep.χ / 2)

def restore (n : ℕ) : Route where
  region := R f.region
  src := ⟨f.highOut, unit⟩
  dst := f.dst
  ticks := f.ticks - (n * D + δ)

/-- At each stage of multiplication nD ticks pass up to the aligned
inputs; with ≥(n+1)D ticks requested there's room to restore to U. -/
def plan (f : Fold) : ℕ → Plan
  | 0 => 0
  | n+1 =>
    if n = 0 then f.direct.plan
    else plan (f.sub n) n + (f.last n).plan + f.combine.plan + (f.restore n).plan

end Fold

/-! ## Thin signals (Logic.3)

In the fixed geometry, with output ray to spatial +z, write
`Z = z - t` (third component of output label).
Make a thin signal, scale `w = K^(-d)`, in coordinate `b Z`.
On this geometry the Gaussian pump exponent at a thin base is
`-π ((sqrt 2 (z+t))² + Z² + 3(x²+y²))`. Thus we use mismatch
`2π sqrt 2 (z+t) b Z / (w sqrt N)`: integration against the
Gaussian produces, besides broad Gaussian masks, the `N`-th root of
the desired thin Gaussian. After calibration at zero (ray parameter
Jacobian `1 / (2 sqrt 2)`), multiply `N` copies.
-/

section
variable [Epoch] [Cur]

def thinAmp : ℂ :=
  ((2 * Real.sqrt 2 : ℝ) : ℂ) / hue model straight

def beat (d b : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt 2 * b * K.val ^ d / Real.sqrt (N : ℝ)

def thinPhase (d b : ℝ) : Quad4 where
  c := 0
  b := 0
  a i j :=
    if i = j then ![-beat d b, 0, 0, beat d b] i else 0

end

structure Thin where
  region : Addr
  d : ℝ
  b : ℝ
  dst : Socket
deriving Inhabited

namespace Thin
variable (t : Thin) [Epoch]

def port (i : ℕ) : Socket := slot t.region i (4 * U)

variable [Cur]

def base (i : ℕ) : Job :=
  single ((L t.region).child i) (.pump U thinAmp) (.pump U 1) (.pump (high 0) 1)
    (t.port i) (thinPhase t.d t.b) 0

def fold : Fold where
  region := R t.region
  src i := ⟨t.port i, unit⟩
  dst := ⟨t.dst, unit⟩
  ticks := N * D

def plan : Plan :=
  (∑ i ∈ Finset.range N, (t.base i).plan) + t.fold.plan N

end Thin

/-! ## Axial geometry

On leg 0 let `θ = s(x+z) - t`, third label; `s = sqrt 2 / 2`.
Along an output ray, with output label Y and negative-leg label X,
`X = step (tx.A Y) + (2/(1-s)) θ e₂`. After the wire (`tx`) is the
delivery socket; thus `step` pulls back from its physical label to
the signal input, aside from this multiple of θ.

Let logical frames advance by left multiplication by `step⁻¹`,
starting at the identity. Crucially the first three powers of `step`
take `e₂` to respectively `e₂`, `reach • e₀`, `reach • e₁`.

Thus the negative-leg logical label differs from output (delivered)
logical label exactly by `b θ` along a new axis at each step,
for the `b` below. `b θ` is also a reparametrization along the ray,
absolute slope `slope`. We call in an appropriate thin signal on leg 0
for each step. The axial filters are conjugating, with signal on leg 2.
-/

namespace Axle

def s : ℝ := Real.sqrt 2 / 2

def shear : ℝ := 2 * s / (1 - s)
def reach : ℝ := (1 + s) / (2 * s)

def step : Mat 3 :=
  ![![0, 1, reach], ![1, 0, 0], ![0, shear, 0]]

def tx : Tx :=
  linear ![![0, 1, 0], ![-1, 0, -reach], ![0, 0, 1]]

def frame : ℕ → Mat 3
  | 0 => unit
  | j+1 => step.inv.mm (frame j)

def slope (j : ℕ) : ℝ := if j = 0 then 2 else 2 * reach
def b (j : ℕ) : ℝ := slope j / (1-s)

def amp (j : ℕ) : ℂ := (slope j : ℂ) / hue model tx

end Axle

/-! ## Smoother -/

/-- One axial smoothing step. Use a thin signal on input 0, a fresh
pump on input 1 and input 2 (negative sign) for `src`. -/
structure Stage where
  region : Addr
  d : ℝ
  index : Fin 3
  src : Socket
  dst : Socket
deriving Inhabited

namespace Stage
variable (t : Stage) [Epoch]

def side : Socket := slot t.region () U

def thin : Thin :=
  ⟨L t.region, t.d, Axle.b t.index, t.side⟩

variable [Cur]

def filter : Job :=
  single (R t.region) (.signal t.side) (.pump (U + fee t.d) (Axle.amp t.index))
    (.signal t.src) t.dst 0 t.d Axle.tx

def plan : Plan := t.thin.plan + t.filter.plan

end Stage

/-- Frame after three axial steps and a conjugating screen. -/
def flipFrame : Mat 3 :=
  (modelFrame 2).inv.mm (Axle.frame 3)

/-- Full smoother at scale `K^(-d)`. -/
structure Smooth where
  region : Addr
  d : ℝ
  src : Socket
  dst : End
  extra : ℝ
deriving Inhabited

namespace Smooth
variable (s : Smooth) [Epoch]

def one : Socket := slot (L (L (L s.region))) () (6 * U) true
def two : Socket := slot (L (L s.region)) () (8 * U) true
def three : Socket := slot (L s.region) () (10 * U)
def four : Socket := slot s.region () (12 * U)

def first : Stage :=
  ⟨L (L (L (L s.region))), s.d, 0, s.src, s.one⟩
def second : Stage :=
  ⟨R (L (L (L s.region))), s.d, 1, s.one, s.two⟩
def third : Stage :=
  ⟨R (L (L s.region)), s.d, 2, s.two, s.three⟩

variable [Cur]

/-- After three stages use a screen to conjugate again. -/
def flip : Job :=
  single (R (L s.region))
    (.pump U (screenGain model straight)⁻¹) (.pump (U + fee (Ep.χ / 2)) 1)
    (.signal s.three) s.four chirp (Ep.χ / 2)

def restore : Route where
  region := R s.region
  src := ⟨s.four, flipFrame⟩
  dst := s.dst
  ticks := D - 4 * δ
  extra := s.extra

/-- Duration D; reserve overdrive used on the blur path. -/
def plan : Plan :=
  s.first.plan + s.second.plan + s.third.plan + s.flip.plan + s.restore.plan

end Smooth

/-! ## Fork & Join

Shared star shapes for the fanout and the sum. Only these two gates
use lower modulations. Input addresses in a row with key k are:

* signal (shared [] in fork; 1 :: k in join)
* calibration pump (2 :: k)
* Gaussian pump (3 :: k)

Output address is 0 :: k in fork and shared [] in join.
-/

abbrev Tooth := Fin grating.n

namespace Fork

def clone (i : Tooth) (j : ℕ) : Addr := [i, j]

/-- One copy per use in the grating, and a read key `[]`. -/
def keys : Finset Addr :=
  insert [] ((Finset.univ.sigma fun i => Finset.range (grating.power i)).image
    fun p => clone p.1 p.2)

def shape : Far.StarGate 3 :=
  .shared keys (some 0)

def label : Addr → Label := shape.copies model [] 1
def P := shape.collision label
def amp (k : Addr) := (screenGain (P k) straight)⁻¹

/-- Frame for the signal input. -/
def hub : Mat 3 := spotFrame (P []) 0

/-- Output frame (identity at the read key). -/
def frame (k : Addr) : Mat 3 := (spotFrame (P k) 0).inv.mm hub

variable [Epoch] [Cur]

def tone (k : Addr) : X 3 := if k = [] then ![τ, 0, 0] else 0

def feed (x : Socket) (a : Addr) : Feed :=
  if a = [] then .signal x
  else if a.headD 0 = 2 then .pump U (amp a.tail)
  else .pump (high (Ep.χ / 2)) 1

def job (r : Addr) (x : Socket) (o : Addr → Socket) : Job where
  region := r
  shape := shape
  label := label
  feed := feed x
  out a := o a.tail
  phase k := modulate (P k) (tone k)
  targetGain := Ep.χ / 2

end Fork

namespace Join

def key (i : Tooth) : Addr := [i]

def tooth (k : Addr) : Tooth :=
  ⟨k.headD 0 % grating.n, Nat.mod_lt _ grating.n_pos⟩

def shape : Far.StarGate 3 :=
  .shared (Finset.univ.image key) none

def label : Addr → Label := shape.copies model [] 1
def P := shape.collision label

def amp (k : Addr) : ℂ :=
  grating.coeff (tooth k) / screenGain (P k) straight

/-- Signal input frame. -/
def frame (i : Tooth) : Mat 3 := spotFrame (P (key i)) 0

variable [Epoch] [Cur]

def tone (i : Tooth) : X 3 := σ⁻¹ • grating.freq i

def feed (x : Tooth → Socket) (a : Addr) : Feed :=
  if a.headD 0 = 1 then .signal (x (tooth a.tail))
  else if a.headD 0 = 2 then .pump U (amp a.tail)
  else .pump (high (Ep.χ / 2)) 1

def job (r : Addr) (x : Tooth → Socket) (o : Socket) : Job where
  region := r
  shape := shape
  label := label
  feed := feed x
  out _ := o
  phase k := modulate (P k) (tone (tooth k))
  targetGain := Ep.χ / 2

end Join

/-! ## DAC -/

/-- Fold latency for grating terms. The cut-to-cut delay
is `D + δ + termTicks + δ`, batch-integral. -/
def termTicks [Epoch] [Cur] : ℤ :=
  N * D - 2 * δ

/-- Root of the DAC blueprint. -/
structure UnitPlan where
  region : Addr
  port : Addr
deriving Inhabited

namespace UnitPlan

variable (u : UnitPlan)

def top := u.region.child ()

def loopArea := L (R u.top)

variable [Epoch]

def center : Socket := slot (L u.top) () U

def copy (k : Addr) : Socket := slot u.top k (4 * U)

def product (i : Tooth) : Socket := slot u.loopArea i U

def pre : Smooth :=
  ⟨L (L u.top), Ep.m, cut u.region, ⟨u.center, Fork.hub⟩, 0⟩

def post : Smooth :=
  ⟨R (R u.top), M, u.copy [], ⟨output u.port, unit⟩, 4 * Ep.ε⟩

variable [Cur]

def fork : Job := Fork.job (R (L u.top)) u.center u.copy

def fold (i : Tooth) : Fold where
  region := (L u.loopArea).child i
  src j := ⟨u.copy (Fork.clone i j), Fork.frame (Fork.clone i j)⟩
  dst := ⟨u.product i, Join.frame i⟩
  ticks := termTicks

def join : Job := Join.job (R u.loopArea) u.product (cut u.region)

def loop : Plan :=
  (∑ i : Tooth, (u.fold i).plan (grating.power i)) + u.join.plan

def plan : Plan :=
  (u.pre.plan + u.fork.plan) + (u.loop + u.post.plan)

end UnitPlan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
