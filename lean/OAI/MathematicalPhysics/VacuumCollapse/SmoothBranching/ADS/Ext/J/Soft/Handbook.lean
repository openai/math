module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Operations

/-!
# Soft solution theory

The interface to the soft solvers of the junction problem. Profiles
are liftable fields, with the appropriate translation character. See
`Lexicon` and `Operations` for definitions, including coordinates
and prices.

* `Fourier`: ribbon algebra.
* `Edge`: reading off Darboux coordinates at MID.
* `Pins`: pins for displacement, notably the **tether** estimate at
  the plane and the pilot **warp** gauge adjustment.
* `Brief`: **plume**, solving on one side at Penrose belt cost.
* `Test`: reduced tests, Green identity at the seam, and linear
  reset for the Gaussian anchor.
* `Sew`: **tug**, a gap-scale solver; and **needle**, producing
  script fields with prescribed jumps.
* `Beacon`: lighting a beacon (quiet sleeve perturbation), for **settle**
  (prescribing linearized constraint data).

Losses range from a `crumb` (plane, tiny in n) to a `fee` (Penrose
belt cost) to a `toll` (fixed F losses). Unless noted, `G` is
**unscaled** and fields and traces use the **Penrose** scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

/-! ## Ribbon algebra

`Pad w v` means `v` is liftable and supported at width `w`.
The pairing is defined intrinsically (`dot`) and agrees with a
table sum. See `RibbonRules.sum`.
-/

section
variable [Zoom]

def Padded (v : Ribbon) := ∃ w, Pad w v

structure RibbonRules : Prop where
  sum (z : Zed) {v w : Ribbon} : Padded v → Padded w →
    (∀ a ∉ Mark.box z, v a * w a = 0) →
    dot v w = ∫ᶻ a : Mark.box z, v a * w a ∂(tabZ _)

  price {v w : Ribbon} {b p q : ℝ} : 0 ≤ b → Pad b v → Padded w →
    Price p v → Price q w → Price (p + q - b) (dot v w)

  lifts {D R : Type} [Reps D R] {U : Set D} {v w : D → Ribbon} {b : ℝ} :
    Rows v U → Rows w U →
    (∀ d ∈ U, Pad b (v d)) → (∀ d ∈ U, Padded (w d)) →
    LiftsOn (fun d => dot (v d) (w d)) U

  comm {v w} : Padded v → Padded w →
    dot v w = dot w v

  add {v v' w} : Padded v → Padded v' → Padded w →
    dot (v + v') w = dot v w + dot v' w

  smul {v w} : Padded v → Padded w → ∀ c : KC,
    dot (c • v) w = c * dot v w

  skew {v w} : Padded v → Padded w →
    omega v w = -omega w v

  price_card {b : ℝ} (z : Zed) : 0 ≤ b → Price (-b) z.val →
    Price (-b) (tabCard (Mark.box z))

  some_price {v} : Padded v → ∃ p, Price p v

end

class Fourier : Prop where
  ribbon [Zoom] : RibbonRules

  spool_spec [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid →
    0 < (spool s).val ∧ ExactPrice (-freqLow s) (spool s).val

/-! ## Track and mid

`Edge.generic`: simple rules in the Gaussian rest frame.
`Edge.mid`: more on the pilot MID, including estimates.
-/

section
variable [Zoom]

/-- Uniform width at the edge, in all variables. -/
def Around (w : ℝ) (x : K) (h : MF) :=
  ∀ X, X 2 = x → Hol h (disc w X)

structure TrackRules (G : Rest) : Prop where
  add {f h} (l x) : Reg f → Reg h →
    track l G x (f+h) = track l G x f + track l G x h

  smul {f} (c : KC) (l x) : Reg f →
    track l G x (c • f) = c • track l G x f

  conjugate {f} (l x) : Reg f →
    track (-l) G x (bar f) = conjR (track l G x f)

  rev {f l} : G.Reversible → Reg f → Flo l f → ∀ x,
    track (-l) G x (revF f) = revR (track l G x f)

  local_eq {f h x p} (l) : Reg f → Reg h →
    (∀ X, High p (X 2 - x) → f X = h X) →
    track l G x f = track l G x h

  retime {f : MF} {x} (l l' : Label) (b q : K) : Reg f → SymF f →
    (∀ X, X 2 = x → ∀ j, f X 2 j = 0) →
    track l' G x
        (fun X => KC.phase (b * X 0 + q * X 1 + (l'.ell - l.ell) * X 3) • f X)
      = track l G x f

  rows {D R : Type} [Reps D R] {U : Set D}
      {l : D → Label} {x : D → K} {f : D → MF} {w : ℝ} :
    LiftsOn l U → LiftsOn x U → Rows f U →
    (∀ d ∈ U, Around w (x d) (f d)) →
    Rows (fun d => track (l d) G (x d) (f d)) U

  pad {f l x} {w : ℝ} : 0 ≤ w → UniformZ w G.g →
    UniformZ w f → Flo l f → Price (-w) l.ell →
    Pad w (track l G x f)

end

section
variable [Zoom] [Request] [Design] [Forecast]

/-- The price width at MID is `s.bandN` even for pitch profiles.
Sharper Pad for narrower input can use `TrackRules.pad` if globally
uniform or `MidRules.pad_thin` locally. -/
structure MidRules (s : Stage) (G : Rest) : Prop where
  around {i h} : Tick s i → Band s i h →
    Around s.bandN 0 h

  pad {i h} : Tick s i → Flo (lab s i) h → Reg h →
    Around s.bandN 0 h → Pad s.bandN (mid s G i h)

  pad_thin {w i h} : Thin s G w → w ≤ s.bandN →
    Price (-w) (lab s i) → Flo (lab s i) h → Reg h →
    (∀ u, Hol (onSlice h) (disc s.bandN 0 ×ˢ disc w u)) →
    Pad w (mid s G i h)

  price {i h} {p : ℝ} : Reg h → Around s.bandN 0 h →
    (∀ X, High s.bandN (X 2) → Price p (h X)) →
    Price (p - fee s) (mid s G i h)

  lip {i h} {p δ : ℝ} : Reg h → Around s.bandN 0 h →
    (∀ X, High s.bandN (X 2) → Price p (h X)) →
    ∀ {G'}, Calm s G' → ClosePilot G G' δ →
    Price (p+δ - toll s) (mid s G i h - mid s G' i h)

end

class Edge : Prop where
  generic [Zoom] {G : Rest} : G.Valid → G.Gaussian → TrackRules G

  mid [Zoom] [Request] [Design] [Forecast] {s : Stage} {G : Rest} :
    s.Valid → Calm s G → MidRules s G

/-! ## Displacement and reduction -/

section
variable [Zoom] [Request] [Design] [Forecast]

/-- A tiny cost even in `n`-units. -/
abbrev crumb (s : Stage) : ℝ := s.ny 0.0000001

/-- Lie derivative of the plane. -/
abbrev drag (s : Stage) (Z : K4 → Fin 4 → KC) : MF :=
  EE.Spot.lieCov Z s.rest.gc

/-- Pinning a displacement at the plane. Use `TrackRules` at
`s.rest` for the linear properties of `pat`. -/
structure Tether (s : Stage) (i : Beat) : Prop where
  solve {v : Ribbon} : Pad (freqLow s) v → pins s i v = v →
    ∃ Z, Flo (tint s i) Z ∧ UniformZ (freqLow s) Z ∧
      (∀ (X : K4) (x : K), Z (Function.update X 2 x) = Z X) ∧
      (∀ p, Price p v → Price (p - crumb s) Z) ∧
      pins s i (pat s i (drag s Z)) = v

  tether {Z} {p : ℝ} : Flo (tint s i) Z → UniformZ (freqLow s) Z →
    Price p (pins s i (pat s i (drag s Z))) →
    ∃ t : Fin 4 → KC,
      (i ≠ 0 → t = 0) ∧ t 2 = 0 ∧ t 3 = 0 ∧
      ∀ X : K4, X 2 = 0 → Price (p - crumb s) (Z X - t)

  zero {Z} : Flo (tint s i) Z → UniformZ (freqLow s) Z →
    (∀ X : K4, X 2 = 0 → Z X = 0) →
    pat s i (drag s Z) = 0

  pat_pad {h} : Flo (tint s i) h → UniformZ (freqLow s) h →
    Pad (freqLow s) (pat s i h)

  pat_price {h} {p : ℝ} : UniformZ (freqLow s) h →
    (∀ X : K4, Price 0 (X 2) → Price p (h X)) →
    Price (p - crumb s) (pat s i h)

end

class Pins : Prop where
  tether [Zoom] [Request] [Design] [Forecast] {s : Stage} {i} :
    s.Valid → Tick s i → i.2 = 0 → Tether s i

  warp_spec [Zoom] [Request] [Design] [Forecast] {s : Stage} :
    s.Valid → WarpSpec s (warp s)

/-! ## Short-range solver -/

class Brief : Prop where
  plume_spec [Zoom] [Request] [Design] [Forecast] {s : Stage} {o} :
    s.Valid → Sign o → PlumeSpec s o (plume s o)

/-! ## Reduced tests -/

section
variable [Zoom] [Request] [Design] [Forecast]

structure TestIn (s : Stage) (i : Beat) (v : Ribbon) : Prop where
  pad : Pad s.bandN v
  free : keep s i v = v
  tick : Tick s i
  static : i.2 = 0

/-- Sharp angular annihilation (`TestRules.upper` below): use a
stationary test with purely high data to test along a low-rate
graph in the belt. The variable `w` here is a pilot width; we do
not increase it, even for widths much lower than the default geometry. -/
def Above (w : ℝ) (v : Ribbon) :=
  ∀ a : Mark, Price (-w) a.key.val → v a = 0

def Periodic {A : Type} (f : K → A) :=
  ∀ u k : K, IntK k → f (u + 2 * K.pi * k) = f u

structure TestRules (s : Stage) (G : Rest) : Prop where
  band {i v} : TestIn s i v → Band s i (test s G i v)

  normal {i v} : TestIn s i v → NormalF (test s G i v)

  jacobi {i v} : TestIn s i v →
    ∀ X ∈ core s, (pen s G).L (test s G i v) X = 0

  trace {i v} : TestIn s i v →
    sight s i (mid s G i (test s G i v)) = v

  uniform {i v} : TestIn s i v → Pad (freqLow s) v →
    UniformZ (freqLow s) (test s G i v)

  broad {i v} : TestIn s i v → Pad (freqLow s) v →
    ∃ h, Broad s G i v h ∧ Shell (freqLow s) (-s.fy 0.3) h ∧
      (∀ p, Price p v → Price (p - s.fy 100) h) ∧
      Set.EqOn (test s G i v) h (core s)

  compare {i v} : TestIn s i v → Pad (freqLow s) v →
    ∀ p, Price p v → ∀ x u, Price (-s.bandR) x →
      Price (p + s.fy 0.4)
        (onSlice (test s G i v) (x,u) - onSlice (shade s i v) (x,u))

  upper {w v} : Thin s G w → w ≤ s.bandN →
    TestIn s 0 v → Above w v →
    ∀ {x : K → K} {a : K → KC}, UniformZ w x → Periodic x → Price (-s.bandR) x →
      UniformZ w a → Periodic a → ∀ j k,
        mean (fun u => a u * test s G 0 v (section4 (x u) u) j k) = 0

  /-- Half Green test including a cap on pin error. For exactly pinned
  traces and exact tangential equation, ask for this at every `p`.
  `n` can include arbitrary slots dual to vanished Gaussian slots. -/
  green {i h n v o} {p q : ℝ} :
    TestIn s (-i) v → Price q v →
    Belt s i h → SymF h →
    Price p (pins s i (mid s G i h)) →
    Sign o → Reg n → Flo (lab s i) n →
    (∀ X, o * X 2 < 0 → n X = 0) →
    (∀ X, 0 ≤ o * X 2 →
      Price p (keepOff 2 ((pen s G).L h + n) X)) →
    Price (p+q - fee s)
      (o • omega (keep s i (mid s G i h)) v - couple (test s G (-i) v) n)

/-- `shade`, unlike `test`, has no global price bound. -/
structure ShadeRules (s : Stage) (i : Beat) : Prop where
  spec {v} : Pad (freqLow s) v → keep s i v = v →
    ShadeSpec s i v (shade s i v)

  price {v p} : Pad (freqLow s) v → keep s i v = v → Price p v →
    ∀ X, Price 0 (X 2) → Price (p - crumb s) (shade s i v X)

  rev {v} : Pad (freqLow s) v → keep s i v = v →
    shade s (-i) (revR v) = revF (shade s i v)

  conjugate {v} : Pad (freqLow s) v → keep s i v = v →
    shade s (-i) (conjR v) = bar (shade s i v)

end

/-! ## Linear reset interface -/

section
variable [Zoom] [Request] [Design] [Forecast]

structure Fits (s : Stage) (G : Rest) (w z : ℝ)
    (fit : MF → Ribbon → MF) : Prop where
  solves {f : MF} {v : Ribbon} : Awake w z f → AwakeData s w v →
    let h := fit f v
    Awake w z h ∧ NormalF h ∧
    (∀ X, High z (X 2) → keepOff 2 (G.L h) X = keepOff 2 f X) ∧
    (∀ X, X 2 = 0 → G.L h X = f X) ∧
    badge s G h = v
  price {f : MF} {v : Ribbon} {p : ℝ} :
    Awake w z f → AwakeData s w v →
    Price p f → Price p v → Price (p - toll s) (fit f v)
  map_add {f g : MF} {u v : Ribbon} :
    Awake w z f → Awake w z g → AwakeData s w u → AwakeData s w v →
    fit (f+g) (u+v) = fit f u + fit g v

/-- Solve, and estimate solutions from their defects (actual tangential
and edge equations and the linear Darboux readings). Global width, but
the estimate is local, on the sleeve or the core. -/
structure ResetFacts (s : Stage) (G : Rest) (w z : ℝ) : Prop where
  solve : ∃ fit, Fits s G w z fit
  estimate {p : ℝ} {h : MF} : Awake w z h → NormalF h →
    (∀ X, High z (X 2) → Price p (keepOff 2 (G.L h) X)) →
    (∀ X, X 2 = 0 → Price p (G.L h X)) →
    Price p (badge s G h) →
    (∀ X, High z (X 2) → Price (p - toll s) (h X))
  belt {p : ℝ} {h : MF} : Awake w z h → NormalF h →
    let f := (pen s G).L (penF s.α h)
    (∀ X ∈ core s, Price p (keepOff 2 f X)) →
    (∀ X, X 2 = 0 → Price p (f X)) →
    Price p (badge s G h) →
    (∀ X ∈ core s, Price (p - fee s) (penF s.α h X))

structure BadgeRules (s : Stage) (G : Rest) : Prop where
  add {h k} : Reg h → Reg k →
    badge s G (h+k) = badge s G h + badge s G k

  data {w z h} : Thin s G w → w ≤ z → z ≤ s.bandN → Awake w z h →
    AwakeData s w (badge s G h)

  price {w z h p} : Awake w z h → w ≤ z → z ≤ s.bandN →
    (∀ X ∈ core s, Price p (penF s.α h X)) →
    Price (p - fee s) (badge s G h)

  lip {w z h p δ} : Awake w z h → w ≤ z → z ≤ s.bandN →
    (∀ X ∈ core s, Price p (penF s.α h X)) →
    ∀ {H}, Calm s H → ClosePilot G H δ →
    Price (p+δ - toll s) (badge s G h - badge s H h)

end

/-! ## Test contract -/

class Test : Prop where
  rules [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → TestRules s G

  tools [Zoom] [Request] [Design] [Forecast] {s : Stage} :
    s.Valid → Tools s (test s) (TestIn s) conjR revR (fee s)

  shade [Zoom] [Request] [Design] [Forecast] {s : Stage} {i} :
    s.Valid → Tick s i → i.2 = 0 → ShadeRules s i

  badge [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → BadgeRules s G

  reset [Zoom] [Request] [Design] [Forecast] {s : Stage} {G : Rest} {w z : ℝ} :
    s.Valid → Calm s G → Thin s G w → w < z → z ≤ s.bandN →
    ResetFacts s G w z

  recover [Zoom] [Request] [Design] [Forecast] {s : Stage} {G : Rest}
      {i} {h : MF} {D : Set K} {p : ℝ} :
    s.Valid → Calm s G → Tick s i → SymF h →
    Flo (lab s i) h → Reg h → (∀ t ∈ D, Fine s h t s.bandN) →
    0 ∈ D → (∀ t ∈ D, |t| ≤ 2) →
    (∀ t ∈ D, disc s.bandN t ⊆ D) →
    (∀ t ∈ D, ∀ a, 0 ≤ a → a ≤ 1 → a*t ∈ D) →
    (∀ X, lane s X ∈ D → ∀ j, h X 2 j = 0) →
    (∀ X, lane s X ∈ D → Price p ((pen s G).L h X)) →
    Price p (sight s i (mid s G i h)) →
    (∀ X, lane s X ∈ D → Price (p - fee s) (h X))

/-! ## Gap solvers -/

class Sew : Prop where
  tug_spec [Zoom] [Request] [Design] [Forecast] {s : Stage} {o d d'} :
    s.Valid → Sign o → Ease s d d' →
    TugSpec s o d d' (tug s o d d')

  needle_spec [Zoom] [Request] [Design] [Forecast] {s : Stage} :
    s.Valid → NeedleSpec s (needle s)

/-! ## Beacon -/

section
variable [Zoom] [Request] [Design] [Forecast]

/-- Unscaled through metrics, for installing a beacon. Before
installation the reference `m` is stationary. After installation
`b` can also have fast dependence; `Flame.lattice` specifies.
The installation is **exact**, also in the field equations. -/
structure Through (s : Stage) (G : Rest) (w : ℝ) (m : Metric) : Prop where
  uniform : UniformZ w m
  sym : SymF m
  reversible : (replace G m).Reversible
  gaussian : (replace G m).Gaussian
  vacuum (X : K4) : High (s.fy (0.31*s.w)) (X 2) → (replace G m).Vacuum X

structure Flame (s : Stage) (G : Rest) (η : ℝ) (xe : K) (m b : Metric) : Prop where
  through : Through s G (s.fy (0.5*s.b')) b

  lattice (X : K4) (y u k : K) : IntK k →
    IntK (s.fast * (s.ct * y / (2 * K.pi) + s.τ * k)) →
    b (X + shift4 y u k) = b X

  price : Price (η - toll s) (b - m)

  lamp : Lamp s G η xe b

end

class Beacon : Prop where
  install [Zoom] [Request] [Design] [Forecast] {s : Stage} {G η xe m} :
    s.Valid → Calm s G → UniformZ (s.fy (0.15*s.b')) G.g →
    Still m → Through s G (s.fy (0.15*s.b')) m →
    Price (s.fy (s.v 236)) (m - G.g) →
    Price (s.fy (0.32*s.w)) (s.α * xe) →
    s.fy (s.v 236) ≤ η →
    ∃ b, Flame s G η xe m b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
