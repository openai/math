module

public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density

/-!
# Long flights: interface (Paper I, §K)

Starting at a distant apocenter on the way in or out of a triple encounter,
we follow many binary revolutions to the middle of the flight connecting it
with another encounter. We compare solutions at specified apocenters rather
than specified times, to keep secular phase error under control.

* `K.far` reads some limiting data of the isolated triple. They specify a
  straight prediction for all sites and an asymptotic binary orbit.
* `K.fly` is the actual endpoint in the many-body system, on an apocenter
  section.
* `Train.report` is used for matching two such endpoints in common units.
* Main results here are specified as props, in particular `K.Spec`. They
  include the error, analytic and NC estimates for this flight comparison,
  and physical safety bounds. All of these are independent of the
  installation or other deeply composed passages at the terminals.

Units: encounter units, with ε = 1 / L. See TrainDefs.
Flight units for site data and the clock: multiply lengths and times by ε.

Minor changes vs Lemma K:
* We don't need the sharpest error near close passes. We will sum some crude
  bounds (worst-case exterior forces throughout). Consequently we allow a
  smaller range for the exponent of grazing encounters; still much more
  than we need. We use an absolute clearance parameter δ rather than the
  exponent.
* Here masses and phase data of the triple are as on the actual initial cut,
  not normalized and not replacing the binary radius by a nominal one.
  Analyticity of our leading data allows comparison with the nominal ones.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

set_option synthInstance.maxSize 512

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {ι κ : Type} {d : ℕ}

/-! ## Middle coordinates -/

/-- Middle report. Last component is binary angular pair, in
stereographic coordinates (away from antipode of first axis). -/
abbrev Middle (κ : Type) (d : ℕ) :=
  Y (Option κ) d × V (d-1) × V (d-1)

namespace Middle

/-- Read angular pair coordinates from a ray. -/
def coords (x : Geographic.Ray d) : V (d-1) × V (d-1) :=
  Center.toQP d (Geographic.stereoInv x)

def density (κ : Type) [Fintype κ] (d : ℕ) (L v : ℝ) : ℝ :=
  (L / v) ^ (d * (Fintype.card κ + 1)) * (v⁻¹) ^ (d - 1)

end Middle

namespace Train

variable (T : Train ι κ) (m : Mass ι)

/-- Good apocenter point for matching in arbitrary units.

Besides the apo condition we require an energy ordering with respect
to smaller apo radii. We use the *Kepler* apo condition here:
the exterior forces will be small. No condition on the direction. -/
structure Good [Fintype ι] [Fintype κ] (z : Phase ι d) : Prop where
  center : m.com z = 0
  rad : T.rad z = 0
  ne : (T.binary m z).1 ≠ 0
  apo : ‖(T.binary m z).1‖ * ‖(T.binary m z).2‖ ^ 2 < T.k m
  order (a : ℝ) (ha : 0 < a) (hlt : a < 1)
      (ha' : ‖(T.binary m z).1‖ * ‖(T.binary m z).2‖ ^ 2 < a * T.k m) :
    m.H (T.write m 1 (Bin.scale a a⁻¹ (T.binary m z), (T.read m 1 z).2)) <
      m.H z

variable [Fintype κ]

/-- Report in encounter units with velocity scale v, scaled site
lengths as usual. -/
def report (L v : ℝ) (z : Phase ι d) : Middle κ d :=
  let u := T.read m L⁻¹ (similarity v z)
  (u.2, Middle.coords u.1.ray)

/-- Explicit conversion to common report in `(L,v)` units for a state
given in `(L₀,v₀)` units. `a=(v/v₀)`, `b=L₀/L`. The direction is
unchanged and the ray's momentum scales by `a`. -/
def convert (a b : ℝ) (u : Bin d × Y (Option κ) d) : Middle κ d :=
  (Y.scale (b * a^2) a⁻¹ u.2,
   Middle.coords (u.1.n, a • u.1.ray.2))

end Train

namespace K

/-- Properties of middle reports. -/
structure Reports (T : Train ι κ) [Fintype ι] [Fintype κ]
    (m : Mass ι) (L v : ℝ) (d : ℕ) : Prop where
  convert {L₀ v₀ : ℝ} (hL₀ : 0 < L₀) (hv₀ : 0 < v₀)
      (u : Bin d × Y (Option κ) d) :
    T.report m L v (similarity v₀⁻¹ (T.write m L₀⁻¹ u)) =
      Train.convert (v / v₀) (L₀ / L) u
  unique {x y : Phase ι d} (hx : T.Good m x) (hy : T.Good m y)
      (hx' : (T.binary m x).n ≠ -axis d 0)
      (hy' : (T.binary m y).n ≠ -axis d 0)
      (he : m.H x = m.H y)
      (h : T.report m L v x = T.report m L v y) : x = y
  density_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
      [Measure.IsAddHaarMeasure (volume : Measure X)]
      (h_dim : Module.finrank ℝ X = Module.finrank ℝ (Middle κ d))
      {f : X → Phase ι d} {x : X} (hf : DifferentiableAt ℝ f x)
      (hx : T.Good m (f x)) (hx' : (T.binary m (f x)).n ≠ -axis d 0)
      (hs : ∀ᶠ y in 𝓝 x, m.com (f y) = 0 ∧ T.rad (f y) = 0) :
    Symp.density (Symp.pull (Symp.ofPairing m.pairing) (fderiv ℝ f x)) =
      Middle.density κ d L v * jac (fderiv ℝ (T.report m L v ∘ f) x)
  scale {x : Phase ι d} (hx : T.Good m x) : T.Good m (similarity v x)

/-! ## The two main maps

Both use a sequence of apocenters. Given the binary energy, to choose the
next apocenter we look for a zero of the radial momentum, closest in time
to a signed Kepler period from the current state. We will only need this
where the closest root is a well isolated transverse zero near that time.
We use a ratio to make the convention scale invariant. -/

def ratio (p : ℝ → Prop) : ℝ :=
  Classical.epsilon fun x => p x ∧ ∀ y, p y → |x-1| ≤ |y-1|

/-- Next phase and running clock. -/
def advance [Fintype ι] (m : Mass ι) (k : ℝ) (binary : Phase ι d → Bin d)
    (s : Side) (u : Phase ι d × ℝ) : Phase ι d × ℝ :=
  let P := s.time (Kepler.period k ((binary u.1).H k))
  let X := m.vf d
  let t := P * ratio fun r =>
    let b := binary (X.flow (P * r) u.1)
    P * r ∈ X.times u.1 ∧ ⟪b.1, b.2⟫ = 0
  (X.flow t u.1, u.2+t)

/-- Extend off the apocenter section by projecting onto zero radial momentum. -/
def project (p : Triple.Pt d) : Triple.Pt d :=
  let n := unitDir p.1.2
  (p.1, p.2.1, p.2.2 - ⟪n, p.2.2⟫ • n)

variable (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side)

/-- Limiting relative velocity (traveler minus station) and binary
apocenter in isolation. Initial data in split `Train.split i`; forward
velocity signs even when going backwards. -/
def far (p : Triple.Pt d) : V d × Bin d :=
  let M := (T.dock i).triple m
  let j := Train.split i
  let step := advance M (T.k m) (Triple.binary d ∘ j.read M) s
  limUnder atTop fun n =>
    let p' := j.read M (step^[n] (j.write M (project p), 0)).1
    (T.rel m i • p'.2.1, Triple.binary d p')

abbrev Input (κ : Type) (d : ℕ) := Triple.Pt d × Y κ d
abbrev Out (κ : Type) (d : ℕ) := (Bin d × Y (Option κ) d) × ℝ

variable [Fintype κ]

/-- Starting values for the straight prediction. -/
def start (u : Input κ d) : Bin d × Y (Option κ) d :=
  let vb := far T m i s u.1
  (vb.2, Y.split (T.sep m) i u.2 0 vb.1)

/-- Straight prediction, `h` revolutions. Last component
is signed time in flight units. -/
def predict (L : ℝ) (h : ℕ) (u : Input κ d) : Out κ d :=
  let c := start T m i s u
  let t := s.time (h / L * Kepler.period (T.k m) (c.1.H (T.k m)))
  ((c.1, Y.free (T.sep m) t c.2), t)

/-- Actual flight, same output coordinates as `predict`. -/
def fly [Fintype ι] (L : ℝ) (h : ℕ) (u : Input κ d) : Out κ d :=
  let z := (T.dock i).write (Train.split i) m L⁻¹ (project u.1, u.2)
  let v := (advance m (T.k m) (T.binary m) s)^[h] (z, 0)
  (T.read m L⁻¹ v.1, v.2 / L)

/-! ## Hypotheses -/

/-- Strict buffers on initial masses and triple data at a distant apo.
Open condition; allows nonzero radial velocity via `project`. -/
structure Cone (p : Triple.Pt d) (k R : ℝ) : Prop where
  masses (a : ι) : m a ∈ Ioo k⁻¹ k
  vel : ‖p.2‖ < k
  far : R < ‖p.1.1‖
  radial : k⁻¹ < s.time ⟪unitDir p.1.1, p.2.1⟫
  radius : ‖p.1.2‖ ∈ Ioo k⁻¹ k
  angular : k⁻¹ < ‖wedge p.1.2 p.2.2‖
  kepler : ‖p.1.2‖ * ‖p.2.2‖ ^ 2 < T.k m - k⁻¹

/-- Exterior pair. -/
def Exterior (i : Option κ) (j l : Option (Option κ)) : Prop :=
  j ≠ l ∧ ¬ (j = Y.traveler ∧ l = Y.station i) ∧
    ¬ (j = Y.station i ∧ l = Y.traveler)

/-- Clearance assumptions on straight lines in flight units. -/
structure Clear (i : Option κ) (b : Mass (Option (Option κ)))
    (y : Y (Option κ) d) (t k δ : ℝ) : Prop where
  initial (j l) (ext : Exterior i j l) :
    k⁻¹ < ‖Y.gap j y - Y.gap l y‖
  along (j l) (ext : Exterior i j l) (x) (hx : x ∈ uIcc 0 t) :
    δ ≤ ‖Y.gap j (Y.free b x y) - Y.gap l (Y.free b x y)‖

/-- Range of the flight bounds. Use any clearance width δ, up to and
including the actual straight clearance (in flight units), provided
L δ^6 ≥ 1. For fixed k, R will be our cutoff for how far one must
start from rendezvous; once the upper cutoff S is chosen we specify C,
both a lower bound on L and the constant used in the estimates. -/
structure Allowed (L : ℝ) (h : ℕ) (u : Input κ d)
    (k R S C δ : ℝ) : Prop where
  cone : Cone T m s u.1 k R
  bounded : ‖u.1.1.1‖ < S
  exterior : ‖u.2‖ < k
  large : C ≤ L
  count : (h : ℝ) / L ∈ Ioo k⁻¹ k
  width : δ ∈ Ioc 0 1
  room : 1 ≤ L * δ ^ 6
  clear : Clear i (T.sep m) (start T m i s u).2
    (predict T m i s L h u).2 k δ

/-! ## Conclusions -/

variable [Fintype ι]

/-- Interior safety on the flight in encounter units, elapsed
time t. -/
structure Safety (L C t : ℝ) (z : Phase ι d) : Prop where
  dia : diameter z.1 ∈ Icc (L / C) (C * L)
  sep : C⁻¹ ≤ minSep z.1
  speed : ‖z.2‖ ≤ C
  binary : ‖(T.binary m z).1‖ ∈ Icc C⁻¹ C
  angular : C⁻¹ ≤ ‖(T.binary m z).G‖
  bound : (T.binary m z).H (T.k m) ≤ - C⁻¹
  gap : ‖z.1 (T.bin 0) - z.1 (T.sta i)‖ ∈ Icc ((1+t)/C) (C*(1+t))

/-- Physical bounds for a portion to or from the middle.
`τ` is the signed duration in flight units; x,y are full states
in encounter units. -/
structure Portion (L C τ : ℝ) (x y : Phase ι d) : Prop where
  duration : s.time τ ∈ Icc C⁻¹ C
  good_start : T.Good m x
  good_end : T.Good m y
  time : L * τ ∈ (m.vf d).times x
  flow : (m.vf d).flow (L * τ) x = y
  safe (t : ℝ) (ht : t ∈ Icc 0 (L * s.time τ)) :
    Safety T m i L C t ((m.vf d).flow (s.time t) x)
  straight (t : ℝ) (ht : t ∈ Icc 0 (L * s.time τ)) :
    ‖((m.vf d).flow (s.time t) x).1 -
      T.spread (T.sites m y.1 + (s.time t - L * τ) • T.sites m y.2)‖ ≤ Real.sqrt L
  spacing (t : ℝ) (ht : t ∈ Ioc 0 C⁻¹) :
    T.rad ((m.vf d).flow (s.time t) x) ≠ 0
  stations (j k : Option κ) : j ≠ k → L / C ≤ ‖x.1 (T.sta j) - x.1 (T.sta k)‖

/-- Flight estimates. The ABound radius is in initial mass and
cut/sticking coordinates; see the conventions at the definition of
`Allowed` and in the file doc. -/
structure Estimates (L : ℝ) (h : ℕ) (u : Input κ d) (C δ : ℝ) : Prop where
  error : ABound (δ/C)
    (fun x => fly T x.1 i s L h x.2 - predict T x.1 i s L h x.2)
    (m,u) (C * (1 + Real.log L) / (L * δ ^ 2))
  physical (ha : ⟪u.1.1.2, u.1.2.2⟫ = 0) :
    Portion T m i s L C (fly T m i s L h u).2
      ((T.dock i).write (Train.split i) m L⁻¹ u)
      (T.write m L⁻¹ (fly T m i s L h u).1)

def ApoSequence (p : Triple.Pt d) : Prop :=
  let (v,b) := far T m i s p
  let M := (T.dock i).triple m
  let j := Train.split i
  ∃ t : ℕ → ℝ, ∃ q : ℕ → Triple.Pt d,
    Tendsto t atTop atTop ∧
    (∀ n,
      s.time (t n) ∈ (M.vf d).times (j.write M p) ∧
      (M.vf d).flow (s.time (t n)) (j.write M p) = j.write M (q n) ∧
      q n ∈ j.dom M ∧
      ⟪(q n).1.2, (q n).2.2⟫ = 0 ∧
      ⟪(q n).2.2, (q n).2.2⟫ + ⟪(q n).1.2, (j.accel M (q n).1).2⟫ < 0) ∧
    Tendsto (fun n => T.rel m i • (q n).2.1) atTop (𝓝 v) ∧
    Tendsto (fun n => Triple.binary d (q n)) atTop (𝓝 b)

/-- Basic bounds and identities for `far`. -/
structure Isolated (p : Triple.Pt d) (C : ℝ) : Prop where
  abound : ABound C⁻¹ (fun x => far T x.1 i s x.2) (m,p) C
  stop : ⟪(far T m i s p).2.1, (far T m i s p).2.2⟫ = 0
  radius : ‖(far T m i s p).2.1‖ ∈ Icc C⁻¹ C
  bound : (far T m i s p).2.H (T.k m) ∈ Icc (-C) (-C⁻¹)
  energy (ha : ⟪p.1.2, p.2.2⟫ = 0) :
    let (v,b) := far T m i s p
    b.H (T.k m) + Y.red (T.sep m) i / 2 * ‖v‖ ^ 2 =
      (Train.split i).H ((T.dock i).triple m) p
  sequence (ha : ⟪p.1.2, p.2.2⟫ = 0) : ApoSequence T m i s p

open NC

/-- Parallel evaluation with arbitrary bit precision.
We allow centers that are not themselves NC input; the supplied
coordinates just have to be within the indicated tolerance (and the
conclusion is for evaluation on the supplied coordinates). -/
def RunsFly (T : Train ι κ) (i : Option κ) (s : Side) (d : ℕ) (k R S C : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃A : Ctx α⦄ ⦃x : α → Mass ι × Input κ d⦄
    ⦃L : α → ℝ⦄ ⦃h : α → ℕ⦄,
    RunsR .nc A x → RunsR .nc A L → Runs .nc A h →
    (∀ᶠ a in A.l, ∃ m u δ,
      Allowed T m i s (L a) (h a) u k R S C δ ∧ dist (x a) (m,u) ≤ δ/C) →
    RunsR .nc A (fun a => fly T (x a).1 i s (L a) (h a) (x a).2)

structure Range (T : Train ι κ) (d : ℕ) (k R S C : ℝ) : Prop where
  one_le : 1 ≤ C
  isolated (i : Option κ) (s : Side) (m : Mass ι) {p : Triple.Pt d}
    (cone : Cone T m s p k R) (hp : ‖p.1.1‖ < S) :
    Isolated T m i s p C
  flight (i : Option κ) (s : Side) (m : Mass ι) (L : ℝ) (h : ℕ) (u : Input κ d) (δ)
    (hp : Allowed T m i s L h u k R S C δ) :
    Estimates T m i s L h u C δ
  runs (i : Option κ) (s : Side) : RunsFly T i s d k R S C

def moveInput (a : ℝ) (Q : V d →L[ℝ] V d) (u : Input κ d) : Input κ d :=
  (Triple.scale (a^2) a⁻¹ (Triple.mapPt Q u.1),
    Y.scale (a^2) a⁻¹ (Y.act Q u.2))

def moveOut (a : ℝ) (Q : V d →L[ℝ] V d) (p : Out κ d) : Out κ d :=
  ((Bin.scale (a^2) a⁻¹ (Q p.1.1.1, Q p.1.1.2),
    Y.scale (a^2) a⁻¹ (Y.act Q p.1.2)),
   a ^ 3 * p.2)

/-- Flight specification in fixed dimensions. -/
structure Flights (T : Train ι κ) (d : ℕ) : Prop where
  valid (k : ℝ) (hk : 1 ≤ k) :
    ∃ R ≥ 1, ∀ S, ∃ C, Range T d k R S C
  move (a : ℝ) (ha : 0 < a) (Q : V d →L[ℝ] V d) (hQ : Isometry Q)
      (m : Mass ι) (hm : m.Pos) (i : Option κ) (s : Side) (L : ℝ) (h : ℕ) (u : Input κ d) :
    fly T m i s L h (moveInput a Q u) =
      moveOut a Q (fly T m i s L h u)

/-- Main interface. -/
structure Spec : Prop where
  reports {ι κ : Type} [Fintype ι] [Fintype κ]
      (T : Train ι κ) {m : Mass ι} (hm : m.Pos)
      {L v : ℝ} (hL : 0 < L) (hv : 0 < v) {d : ℕ} (hd : d = 2 ∨ d = 3) :
    Reports T m L v d
  flights {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
      (T : Train ι κ) {d : ℕ} (hd : d = 2 ∨ d = 3) :
    Flights T d

end K

end OAI.MathematicalPhysics.NewtonianGravity.One
