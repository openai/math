module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Mode laws for glider stations

The oscillator and slot inverses at emission stations and junctions,
and isolated-slot calculations. See F E2 and ADS, jfabric (isolated
variation), jbelt (solver on hard bands). `ModeTheory` collects results
from the spectral analysis.

For the junction inverses:

* `Mode.Inheritance` gives a scalar oscillator regularity criterion
  for restricting the inversion from a broad spectral window.
* `Mode.Playing` and `Mode.Calibration`: slot and isolated-root
  calculations.
* `Mode.Polynomial`: approximation of roots and isolated action
  responses by polynomials across frequency.
* `Mode.Board` (fixed keyboard), `Mode.Ensemble` (one junction):
  the solver and isolated frequency theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

namespace Mode

/-! ## Restricting the inversions -/

/-- Stability conditions on a more refined scalar spectral space.
Here `P` is only relevant on `Wide`. -/
structure Stable (w R : ℝ) (l : Label) (P : (K4 → KC) → Prop) : Prop where
  zero : P 0
  add {u v} : Wide R l u → Wide R l v → P u → P v → P (u + v)
  smul (a : KC) {u} : Wide R l u → P u → P (a • u)
  closed {u} : Wide R l u → (∀ b, ∃ v, Wide R l v ∧ P v ∧ Price b (u - v)) → P u
  radial {u} : Wide R l u → P u → P (fun X => X 2 • u X)
  angular {g : K → KC} (hg : UniformZ w g)
    (per : ∀ s k, IntK k → g (s + k * (2 * K.pi)) = g s)
    {u} : Wide R l u → P u → P (fun X => g (X 3) * u X)
  deriv (i : Fin 4) {u} : Wide R l u → P u → P (Cal.D i u)

/-- Scalar regularity criterion. -/
def OscRule (p : Plane) (R : ℝ) (l : Label) (P : (K4 → KC) → Prop) : Prop :=
  ∀ ⦃σ : K⦄, (σ = 1 ∨ σ = -1) → ∀ ⦃u⦄, Wide R l u → P (p.osc l σ u) → P u

/-- Quantitative version for corrections modulo the scalar space. -/
def OscPrice (p : Plane) (R : ℝ) (l : Label) (P : (K4 → KC) → Prop) : Prop :=
  ∃ loss : ℝ, ∀ ⦃σ : K⦄, (σ = 1 ∨ σ = -1) → ∀ ⦃u f⦄,
    Wide R l u → Wide R l f → P f →
    ∀ d, Price d (p.osc l σ u - f) →
    ∃ v, Wide R l v ∧ P v ∧ Price (d - loss) (u - v)

/-- Each component has the property. -/
def Each (P : (K4 → KC) → Prop) (u : MF) : Prop :=
  ∀ i j, P (fun X => u X i j)

/-- The solution operation respects a scalar space. -/
def Preserves (G : Rest) (R : ℝ) (l : Label) (Y : MF) (P : (K4 → KC) → Prop) : Prop :=
  ∀ ⦃f : MF⦄ ⦃a : KC⦄, Wide R l f → SymF f → (Y = 0 → a = 0) →
    Each P f → Each P (G.answer Y f a).1

/-- Inheritance criterion for spectral subspaces. -/
def Inheritance (p : Plane) (G : Rest) (w R : ℝ) (l : Label) (Y : MF) : Prop :=
  ∀ ⦃P⦄, Stable w R l P → OscRule p R l P → Each P Y → Preserves G R l Y P

end Mode

/-- Sliding derivative of normalized impedance. -/
def Keyboard.d' (t : Keyboard) (n : Note) : K :=
  difZ (fun δ => t.d (t.slide δ n)) 0 1

/-- Density tested by a direct insertion. -/
def Keyboard.directDensity (t : Keyboard) (n : Note) : MF :=
  t.G.D2 (t.X n) (bar (t.X n))

/-- Counterterm density. -/
def Keyboard.counter (t : Keyboard) (r : Reed) : MF :=
  fun X => -((2 * (t.slope r / |t.slope r|))⁻¹) •
    difZ (fun δ => t.directDensity (t.slide δ (t.center r)) X) 0 1

/-- Coordinates for polynomial approximations (positive charge). -/
def Reed.args (r : Reed) : Fin 4 → K :=
  ![r.q, r.q⁻¹, r.B, r.level]

variable [Request] [Design] [Forecast]

/-- Plane keyboard (same as `Keyboard.ideal` based on the stage frame). -/
def Stage.ideal (s : Stage) : Keyboard :=
  ⟨{ s.frame with α := 0 }, s.rest⟩

namespace Params

/-- Width for analytic variation in an isolated frequency. -/
abbrev slideR (p : Params) := p.ny (p.v 230.450003)

/-- Precision in close-to-wave estimates at a tuned note. -/
abbrev tuning (p : Params) := p.ny (p.v 230.450009)

end Params

namespace Mode

/-! ## Inversion -/

/-- Inversion at an audible label, without slot. -/
structure Vacant (s : Stage) (t : Keyboard) (w : ℝ) (l : Label) (g : ℝ) : Prop where
  pass : t.G.Pass l 0 (Wide s.bandR l) (g + s.overhead)
  inheritance : Inheritance s.toPlane t.G w s.bandR l 0
  osc_vacant : OscPrice s.toPlane s.bandR l (fun f => f = 0)
  osc_sector (h₀ k₀ : K) {L W : ℝ} (hL : 0 ≤ L) (hW : w ≤ W) :
    OscPrice s.toPlane s.bandR l (s.Sector l h₀ k₀ L W)
  sector (h₀ k₀ : K) {L W : ℝ} (hL : 0 ≤ L) (hW : w ≤ W) :
    Preserves t.G s.bandR l 0 (s.Sector l h₀ k₀ L W)

/-- Inversion with a tuned note retained. -/
structure Retained (s : Stage) (t : Keyboard) (w : ℝ) (l : Label) (n : Note) : Prop where
  pass : t.G.Pass l (t.pin n) (Wide s.bandR l) s.pinLoss
  inheritance : Inheritance s.toPlane t.G w s.bandR l (t.pin n)
  pin_sector : s.MatrixSector l n.level n.key 0 w (t.pin n)
  X_sector : s.MatrixSector l n.level n.key 0 w (t.X n)
  gap : GapOff s.toPlane s.bandR l n.2 (s.ny (s.v 230.450001))
  osc_sector {L W : ℝ} (hL : 0 ≤ L) (hW : w ≤ W) :
    OscPrice s.toPlane s.bandR l (s.Sector l n.level n.key L W)
  sector {L W : ℝ} (hL : 0 ≤ L) (hW : w ≤ W) :
    Preserves t.G s.bandR l (t.pin n) (s.Sector l n.level n.key L W)

/-! ## Isolated frequencies -/

/-- Laws at a test reed. -/
structure Calibration (s : Stage) (t : Keyboard) (r : Reed) : Prop where
  play_iff (k : K) :
    s.Tuned (t.play r k) ↔ Price s.pinR (k - s.baseKey r)
  center : s.Tuned (t.center r)
  root : Price (s.fy 0.46) (t.root r - s.baseKey r)
  slope : Price (s.fy 0.46) (t.slope r - 2 * r.q * s.τ)
  slope_ne : t.slope r ≠ 0
  sign : t.slope r / |t.slope r| = r.q / |r.q|
  d : t.d (t.center r) = 0
  deriv : t.d' (t.center r) = r.q / |r.q|
  pos : 0 < t.r₀ r
  factor : Price (s.fy 0.46) (t.r₀ r - (K.sqrt |2 * r.q * s.τ|)⁻¹)
  opp : s.TestReed r.opp
  root_opp : t.root r.opp = -t.root r
  slope_opp : t.slope r.opp = -t.slope r

/-- Laws at a tuned note. -/
structure Playing (s : Stage) (t : Keyboard) (n : Note) : Prop where
  reed : s.TestReed (t.reed n)
  bias : Price (s.ny (s.v 230.4500099)) (t.bias n)
  pin_ne : t.pin n ≠ 0
  sec : (t.G.answer (t.pin n) 0 1).2 = (t.d n : KC)
  clean : t.G.Clean n.lab (t.pin n) 0 1 (t.X n) (t.d n : KC)
  pin_wide : Wide s.bandR n.lab (t.pin n)
  X_wide : Wide s.bandR n.lab (t.X n)
  supported (X : K4) (hne : t.pin n X ≠ 0 ∨ t.X n X ≠ 0) : Price (-s.pitchR) (X 2)
  pin_price : Price (-s.overhead) (t.pin n)
  X_price : Price (-s.overhead) (t.X n)
  pin_close : Price s.tuning (t.pin n - (t.r₀ (t.reed n))⁻¹ • s.dual n)
  X_close : Price s.tuning (t.X n - t.r₀ (t.reed n) • s.wave n)
  meter (u : K) :
    Price s.tuning
      ((∫ᶻ x, EE.pair (bar (t.pin n) (section4 x u))
        (t.X n (section4 x u))) - (s.clockRate u : KC))
  taylor {b : ℝ} (hb : Price b (t.bias n)) :
    Price (2 * b - s.pinLoss) (t.d n - n.q / |n.q| * t.bias n)
  derivative {b : ℝ} (hb : Price b (t.bias n)) :
    Price (b - s.pinLoss) (t.d' n - n.q / |n.q|)
  speed :
    let iT (u : MF) : MF := fun X => (KC.I * t.t X) • u X
    listen (t.X n) (t.G.L (iT (t.X n)) - iT (t.G.L (t.X n))) = (t.d' n : KC)
  opp : s.Tuned n.opp
  d_opp : t.d n.opp = t.d n
  pin_opp : t.pin n.opp = bar (t.pin n)
  X_opp : t.X n.opp = bar (t.X n)
  rev_pin : revF (t.pin n) = bar (t.pin n)
  rev_X (h : t.G.Reversible) : revF (t.X n) = bar (t.X n)
  pin_slide (δ : K) :
    t.pin (t.slide δ n) = t.modulate δ (t.pin n)
  hol_d :
    Hol (fun δ => t.d (t.slide δ n)) (disc s.slideR 0)
  hol_X (X : K4) :
    Hol (fun δ => t.modulate (-δ) (t.X (t.slide δ n)) X) (disc s.slideR 0)
  hol_price {δ : K} (hδ : δ ∈ disc s.slideR 0) :
    Price (-s.overhead) (t.d (t.slide δ n)) ∧ Price (-s.overhead) (t.X (t.slide δ n))

/-! ## Test insertions -/

/-- A price hypothesis for test fields: only a core region matters. -/
def CorePrice (s : Stage) (p : ℝ) (H : MF) : Prop :=
  ∀ X : K4, Price (-s.pitchR) (X 2) → Price p (H X)

/-- Variation laws at a tuned note, for a stationary test. -/
structure AtNote (s : Stage) (t : Keyboard) (H : MF) (n : Note) : Prop where
  direct {p : ℝ} (h : CorePrice s p H) : Price (p - s.overhead) (t.direct H n)
  taylor {b p : ℝ} (hb : Price b (t.bias n)) (h : CorePrice s p H) :
    Price (p + 2 * b - s.pinLoss) (t.dVar H n - t.P H (t.reed n))
  hol : Hol (fun δ => t.direct H (t.slide δ n)) (disc s.slideR 0)
  hol_price {p : ℝ} (h : CorePrice s p H) {δ : K} (hδ : δ ∈ disc s.slideR 0) :
    Price (p - s.overhead) (t.direct H (t.slide δ n))
  opp : t.direct H n.opp = t.direct H n
  star : t.direct (bar H) n = conj (t.direct H n)
  reversal (h : t.G.Reversible) : t.direct (revF H) n = t.direct H n

/-- Counterterm laws at a test reed, for a stationary test. -/
structure AtReed (s : Stage) (t : Keyboard) (H : MF) (r : Reed) : Prop where
  price {p : ℝ} (h : CorePrice s p H) : Price (p - s.pinLoss) (t.a H r)
  via_counter : t.a H r = couple H (t.counter r)
  opp : t.a H r.opp = t.a H r
  star : t.a (bar H) r = conj (t.a H r)
  reversal (h : t.G.Reversible) : t.a (revF H) r = t.a H r

/-- Counterterm density properties. -/
structure CounterLaw (s : Stage) (t : Keyboard) (r : Reed) : Prop where
  profile : Profile 0 (t.counter r)
  support (X : K4) (hne : t.counter r X ≠ 0) : Price (-s.pitchR) (X 2)
  price : Price (-s.pinLoss) (t.counter r)
  opp : t.counter r.opp = t.counter r
  real : bar (t.counter r) = t.counter r
  reversal (h : t.G.Reversible) : revF (t.counter r) = t.counter r

/-- Laws for stationary insertions. -/
structure Insertions (s : Stage) (t : Keyboard) : Prop where
  counter {r} (hr : s.TestReed r) : CounterLaw s t r
  note {H} (reg : Reg H) (still : Still H) {n} (hn : s.Tuned n) : AtNote s t H n
  reed {H} (reg : Reg H) (still : Still H) {r} (hr : s.TestReed r) : AtReed s t H r

/-! ## Lifting -/

/-- Liftability laws on the frequency domains. -/
structure Liftable (s : Stage) (t : Keyboard) : Prop where
  root : LiftsOn t.root {r | s.TestReed r}
  slope : LiftsOn t.slope {r | s.TestReed r}
  d : LiftsOn t.d {n | s.Tuned n}
  pin : LiftsOn (fun z : Note × K4 => t.pin z.1 z.2) {z | s.Tuned z.1}
  X : LiftsOn (fun z : Note × K4 => t.X z.1 z.2) {z | s.Tuned z.1}
  directDensity :
    LiftsOn (fun z : Note × K4 => t.directDensity z.1 z.2) {z | s.Tuned z.1}
  counter : LiftsOn (fun z : Reed × K4 => t.counter z.1 z.2) {z | s.TestReed z.1}
  direct {H} (reg : Reg H) (still : Still H) : LiftsOn (t.direct H) {n | s.Tuned n}
  a {H} (reg : Reg H) (still : Still H) : LiftsOn (t.a H) {r | s.TestReed r}

/-! ## Polynomial approximation -/

/-- Radial analyticity data for polynomial approximation.
Only a match with `H` at the core matters. -/
def RadialData (s : Stage) (p : ℝ) (H : MF) : Prop :=
  ∃ u : K × K → KM, Reg u ∧
    (∀ x v, Price (-s.pitchR) x → u (x, v) = H (section4 x v)) ∧
    (∀ v, Hol (fun x => u (x, v)) (disc (-s.fy 0.3) 0)) ∧
    ∀ x ∈ disc (-s.fy 0.3) 0, ∀ v, Price p (u (x, v))

/-- Polynomial approximation across frequencies. -/
structure Polynomial (s : Stage) (t : Keyboard) : Prop where
  root (σ : K) :
    ∃ P : MvPolynomial (Fin 4) K, P.totalDegree ≤ s.m.v 230.08 ∧
      ∀ r : Reed, s.TestReed r → r.spin = σ → 0 < r.q →
        Price (s.fy (s.v 230.071)) (t.root r - P.eval r.args)
  response {H} (reg : Reg H) (still : Still H)
    {p : ℝ} (hr : RadialData s p H) (σ : K) :
    ∃ P : MvPolynomial (Fin 4) KC, P.totalDegree ≤ s.m.v 230.08 ∧
      ∀ r : Reed, s.TestReed r → r.spin = σ → 0 < r.q →
        Price (p + s.fy (s.v 230.071)) (t.P H r - P.eval (fun i => (r.args i : KC)))

/-! ## Plane and comparison -/

/-- The exact plane formulas and sharp counterterm bound.
`Theta` in the counterterm formula need not be periodic; it occurs
only through derivatives after phase cancellation. -/
structure IdealLaw (s : Stage) (r : Reed) : Prop where
  root : s.ideal.root r = s.baseKey r
  center : s.ideal.center r = s.baseNote r
  slope : s.ideal.slope r = 2 * r.q * s.τ
  X : s.ideal.X (s.baseNote r) = s.ideal.r₀ r • s.wave (s.baseNote r)
  pin : s.ideal.pin (s.baseNote r) = (s.ideal.r₀ r)⁻¹ • s.dual (s.baseNote r)
  derivative (Z : K4) :
    difZ (fun δ => s.ideal.modulate (-δ) (s.ideal.X (s.ideal.slide δ (s.baseNote r))) Z)
      0 1 = ((s.τ * (s.θ (Z 3) - Z 3)) • KC.I) • s.ideal.X (s.baseNote r) Z
  counter :
    let u := s.ideal.X (s.baseNote r)
    let v : MF := fun Z => ((s.τ * s.θ (Z 3)) • KC.I) • u Z
    s.ideal.counter r = (-((2 * (r.q / |r.q|))⁻¹)) •
      (s.rest.D2 v (bar u) + s.rest.D2 u (bar v))
  sharp_a
    (charge : ExactPrice (-s.bandN) r.q)
    (pitch : Price 0 (r.B / r.q))
    {H : MF} (reg : Reg H) (still : Still H)
    {p : ℝ} (price : ∀ X : K4, Price 0 (X 2) → Price p (H X)) :
    Price p (s.ideal.a H r)

/-- Price agreement of two calibrations, comparing also at the same note
(the reed may change). -/
structure Comparison (s : Stage) (t t' : Keyboard) (v : ℝ) : Prop where
  root {r} (h : s.TestReed r) : Price v (t.root r - t'.root r)
  slope {r} (h : s.TestReed r) : Price v (t.slope r - t'.slope r)
  r₀ {r} (h : s.TestReed r) : Price v (t.r₀ r - t'.r₀ r)
  bias {n} (h : s.Tuned n) : Price v (t.bias n - t'.bias n)
  pin {n} (h : s.Tuned n) : Price v (t.pin n - t'.pin n)
  X {n} (h : s.Tuned n) : Price v (t.X n - t'.X n)
  d {n} (h : s.Tuned n) : Price v (t.d n - t'.d n)
  reed {r} (h : s.TestReed r) {H} (reg : Reg H) (still : Still H)
    {p : ℝ} (price : CorePrice s p H) :
    Price (p + v) (t.P H r - t'.P H r) ∧ Price (p + v) (t.a H r - t'.a H r)
  note {n} (h : s.Tuned n) {H} (reg : Reg H) (still : Still H)
    {p : ℝ} (price : CorePrice s p H) :
    Price (p + v) (t.P H (t.reed n) - t'.P H (t'.reed n)) ∧
    Price (p + v) (t.a H (t.reed n) - t'.a H (t'.reed n))

/-! ## Station laws -/

/-- Stability comparing with a solution at a shifted carrier.
`Y'` and `u` are fields after removing that extra carrier. -/
structure Stability (s : Stage) (G G' : Rest) (p : ℝ) : Prop where
  modulated {l l' : Label} (hl : s.Audible l)
    {Y Y' : MF} {loss : ℝ} (pass : G.Pass l Y (Wide s.bandR l) loss)
    (zero : Y = 0 → Y' = 0)
    (light : Light Y')
    (wide : Wide s.bandR l Y')
    (slot : Price p (Y' - Y))
    {δ : K} (shift : Price p δ) (bounded : Price 0 δ)
    {f : MF} (source : Wide s.bandR l f) (sym : SymF f)
    {a : KC} (goal : Y = 0 → a = 0)
    {u : MF} {c : KC}
    (sol : G'.Solution l' (s.frame.modulate δ Y') (s.frame.modulate δ f) a
      (s.frame.modulate δ u) c)
    (wu : Wide s.bandR l u)
    {q : ℝ} (price : Price q (u, c)) :
    Price (p + q - s.fy 10 - loss) ((u, c) - G.answer Y f a)

/-- The solver at a geometry width. -/
structure Inversions (s : Stage) (t : Keyboard) (w : ℝ) : Prop where
  vacant {l : Label} (hl : s.Audible l)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ s.fy 0.1)
    (gap : s.Gap l g) :
    Vacant s t w l g
  retained {l : Label} {i : Voice} (hi : i.Valid l) (ht : s.Tuned (l.note i)) :
    Retained s t w l (l.note i)

/-- Theorems at one keyboard. -/
structure Board (s : Stage) (t : Keyboard) : Prop extends Inversions s t (s.fy s.b') where
  playing {n} (hn : s.Tuned n) : Playing s t n
  calibration {r} (hr : s.TestReed r) : Calibration s t r
  insertions : Insertions s t
  liftable : Liftable s t
  polynomial : Polynomial s t

/-- Junction mode laws, at a valid stage. -/
structure Ensemble (s : Stage) : Prop where
  keys {G} (h : s.Timber G) : Board s (s.keys G)
  ideal : Board s s.ideal
  ideal_law {r} (hr : s.TestReed r) : IdealLaw s r
  thin {w : ℝ} (hw : w ≤ s.fy s.b') (hp : s.toPlane.Valid w)
    {G} (h : Pilot s.toPlane w (s.fy ((1 - s.β) / 2)) G) :
    Inversions s (s.keys G) w
  thin_ideal {w : ℝ} (hw : w ≤ s.fy s.b') (hp : s.toPlane.Valid w) :
    Inversions s s.ideal w
  comparison {G} (h : s.Timber G) : Comparison s (s.keys G) s.ideal (s.fy 0.45)
  X_base {G} (h : s.Timber G) {n} (hn : s.Tuned n)
    {b : ℝ} (hb : Price b (s.Λ n)) (hub : b ≤ s.fy 0.4) :
    let j := s.baseNote ((s.keys G).reed n)
    Price (b - s.pinLoss) ((s.keys G).X n -
      fun X => KC.phase ((n.b - j.b) * X 0 + (n.key - j.key) * X 3) • s.ideal.X j X)
  lipschitz {G G'} (h : s.Timber G) (h' : s.Timber G')
    {p : ℝ} (lam : Price p (G.lam - G'.lam))
    (pilot : ∀ X : K4, Price (s.fy 0.4) (X 2) → Price p (G.g X - G'.g X)) :
    Comparison s (s.keys G) (s.keys G') (p - s.fy 10)
  stability {G G'} (h : s.Timber G) (h' : s.Timber G')
    {p : ℝ} (lam : Price p (G.lam - G'.lam))
    (pilot : ∀ X : K4, Price (s.fy 0.4) (X 2) → Price p (G.g X - G'.g X)) :
    Stability s (s.keys G).G (s.keys G').G p

end Mode

/-- Glider oscillator and mode calculations. -/
class ModeTheory : Prop where
  hermite [Zoom] : Hermite.Laws
  size [Zoom] : Hermite.SizeLaw
  spectral [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : p.SpectralLaws w
  energy [Zoom] : Mode.EnergyLaws
  plane [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : Mode.PlaneSolver p w
  ensemble [Zoom] [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid) :
    Mode.Ensemble s
  emission [Zoom] {unit : ℝ} (hu : 0 < unit)
    {p : Plane} (hp : p.Valid (Emission.geometry unit))
    {G} (pilot : Pilot p (Emission.geometry unit) (0.5 * unit) G)
    {α : K} (ha : ExactPrice (0.5 * unit) α) :
    Emission.Laws unit p (G.pen α)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
