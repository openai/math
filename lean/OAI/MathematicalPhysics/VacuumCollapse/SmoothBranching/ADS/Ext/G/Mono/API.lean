module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# High linear operators, one mode at a time

We set up the single-mode problems within a G stage.
`Theory` asserts solvability, with estimates.

* We work on the amplitude after factoring off a scalar wave phase.
  For example a wave operator L gives the equation
  `L(exp(iφ) h) = exp(iφ) f` with h,f slow.
* We work in families, demanding analyticity along arcs, for the slow
  data including amplitudes and normalized symbols, but not the
  phase itself. We can even allow pole-like behavior of the
  phase and get inversion extending across a singular parameter.
* We allow prescribed support (called W); we only need symbol
  tests on W.
* A second-order problem may have nondegenerate wave symbol
  (mixed case), or instead be led by transport (pure case).
  These refer to legs of the wave pulses: mixed has two distinct
  directions; pure runs along one direction.

Phases passed to operators are in cycles (φ/2π in the example).
Spacetime operators use the coordinate frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc AxK
open scoped Matrix

section

variable [Zoom]
variable {I I₀ X X₀ : Type}

/-! ## The problems come in families on the given support. -/

/-- Family pad, mesh, support, and which parameter labels are regular for the phase. -/
structure Desk (I X : Type) where
  P : Pad I
  M : Mesh X
  W : Set (I × X)
  live : Set I := Set.univ

variable {Y Y₀ Z Z₀ : Type}

namespace Desk
variable (D : Desk I X)

abbrev Reg : Set I :=
  D.P.s ∩ D.live

abbrev On (R : I → X → Prop) :=
  ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i,x) ∈ D.W → R i x

abbrev Live (R : I → X → Prop) :=
  ∀ i ∈ D.Reg, ∀ x ∈ D.M.s, (i,x) ∈ D.W → R i x

variable [Arcs X]

abbrev Lined := D.M.Lined D.P D.W

variable [Reps I I₀] [Reps X X₀] [Reps Y Y₀] [Prices Y] [Arcs Y]

/-- Coefficient bound; only where we need the coefficient. -/
abbrev Has (p : ℝ) (f : I → X → Y) :=
  Fringe ((D.P.prod D.M.pad).cut D.W) p (Function.uncurry f)

variable [Zero Y]

/-- Family of fields supported in W. -/
abbrev Runs (p : ℝ) (f : I → X → Y) :=
  Hem (D.P.prod D.M.pad) D.W p (Function.uncurry f)

/-- Just one field supported in the corresponding fiber. -/
abbrev Run (i : I) (p : ℝ) (f : X → Y) :=
  Hem D.M.pad {x | (i,x) ∈ D.W} p f

end Desk

section
variable [Reps I I₀] [Reps X X₀] [Arcs X]
variable [Reps Y Y₀] [Prices Y] [Arcs Y] [Zero Y] [SMul KC Y]
variable [Reps Z Z₀] [Prices Z] [Arcs Z] [Zero Z] [SMul KC Z]

/-- Solution property, including a priori estimate on any regular fiber.
The estimate does not require source regularity on the fiber. -/
structure Key (D : Desk I X)
    (E : I → (X → Y) → (X → Z) → Prop) : Prop where
  solve {p} {f} : D.Runs p f →
    ∃ h, D.Runs (p - 10) h ∧ ∀ i ∈ D.Reg, E i (f i) (h i)
  price {i} : i ∈ D.Reg → ∀ {p f q h},
    (∀ x ∈ D.M.s, Price p (f x)) → D.Run i q h → E i f h →
    ∀ x ∈ D.M.s, Price (p - 10) (h x)
  unique {i} : i ∈ D.Reg → ∀ {f q h q' h'},
    D.Run i q h → D.Run i q' h' → E i f h → E i f h' → Set.EqOn h h' D.M.s
  scaled {i} : i ∈ D.Reg → ∀ {f q h f' q' h'},
    D.Run i q h → D.Run i q' h' → E i f h → E i f' h' →
    ∀ a : KC, Set.EqOn f' (a • f) D.M.s → Set.EqOn h' (a • h) D.M.s

theorem Key.bound {D : Desk I X} {E : I → (X → Y) → (X → Z) → Prop}
    (k : Key D E) {i} (hi : i ∈ D.Reg) {p f q h}
    (hf : D.Run i p f) (hh : D.Run i q h) (e : E i f h) :
    ∀ x ∈ D.M.s, Price (p - 10) (h x) :=
  k.price hi (fun _ hx => hf.price hx) hh e

end

/-- Basic equation after conjugating by a phase. -/
def Phased [SMul KC Y] [SMul KC Z] (U : Set X)
    (φ : X → K) (L : (X → Z) → X → Y)
    (f : X → Y) (h : X → Z) : Prop :=
  ∀ x ∈ U, L (fun y => KC.wave (φ y) • h y) x = KC.wave (φ x) • f x

/-! ## Phase and symbol tests -/

variable [Reps I I₀]

structure Reciprocal [Arcs X] [Reps X X₀]
    (D : Desk I X) (p : ℝ) (a : I → X → K) : Prop where
  nonzero : D.On fun i x => a i x ≠ 0
  has : D.Has p fun i x => (a i x)⁻¹

/-- Inverse frequency and phase. No size assumption on the phase. -/
structure Tone [Arcs X] [Reps X X₀] [Sub X] [Prices X]
    (D : Desk I X) (φ : I → X → K) (μ : I → K) : Prop where
  scale : D.Has 0.09 fun i _ => μ i
  valid : D.Live fun i x => μ i ≠ 0 ∧ HolAt (φ i) x

/-- Wave covector in radians. -/
def waveK (φ : KV 4 → K) (x : KV 4) : KV 4 :=
  (2*K.pi) • fun j => difZ φ x (Pi.single j 1)

/-- Normalized first-order symbol data. -/
structure Mode (D : Desk I (KV 4)) (φ : I → KV 4 → K)
    (μ : I → K) (θ : I → KV 4 → KV 4) : Prop extends Tone D φ μ where
  theta : D.Has (-0.005) θ
  covector : D.Live fun i x => θ i x = μ i • waveK (φ i) x

def SquareLaw (D : Desk I (KV 4))
    (g : I → KV 4 → Sq 4 K) (φ : I → KV 4 → K)
    (μ ρ : I → K) (Δ : I → KV 4 → K) : Prop :=
  D.Live fun i x =>
    Δ i x = μ i * ρ i * (waveK (φ i) x ⬝ᵥ (g i x *ᵥ waveK (φ i) x))

/-- Normalized quadratic wave symbol is nonzero with regularity of its reciprocal. -/
structure Mixed (D : Desk I (KV 4)) (g : I → KV 4 → Sq 4 K)
    (φ : I → KV 4 → K) (μ : I → K) (θ : I → KV 4 → KV 4)
    (ρ : I → K) (Δ : I → KV 4 → K) : Prop
    extends Mode D φ μ θ where
  spacing : D.Has 0.09 fun i _ => ρ i
  delta : D.Has (-0.005) Δ
  inverse : Reciprocal D (-0.005) Δ
  valid_spacing : D.Live fun i _ => ρ i ≠ 0
  square : SquareLaw D g φ μ ρ Δ

/-- Normalized quadratic symbol is small even scaling it by just one
inverse-frequency power; the first-order transport symbol now matters. -/
structure Pure (D : Desk I (KV 4)) (g : I → KV 4 → Sq 4 K)
    (φ : I → KV 4 → K) (μ : I → K) (θ : I → KV 4 → KV 4)
    (Δ : I → KV 4 → K) : Prop
    extends Mode D φ μ θ where
  delta : D.Has 0.010 Δ
  square : SquareLaw D g φ μ (fun _ => 1) Δ

/-! ## Optical transport -/

/-- Directional derivative written out in constant directions. -/
def Opt (V : TS K → TS K) (h : TS K → KC) (x : TS K) : KC :=
  (V x).1 • difZ h x (1,0,0) +
  (∑ j, (V x).2.1 j • difZ h x (0,Pi.single j 1,0)) +
  (∑ j, (V x).2.2 j • difZ h x (0,0,Pi.single j 1))

structure Optical (D : Desk I (TS K)) (V : I → TS K → TS K)
    (φ : I → TS K → K) (μ : I → K) (d : I → TS K → K) : Prop
    extends Tone D φ μ where
  velocity : D.Has (-100 * σG) V
  symbol : D.Has (-0.005) d
  inverse : Reciprocal D (-0.005) d
  exact_symbol : D.Live fun i x =>
    d i x = μ i * (2*K.pi) * difZ (φ i) x (V i x)

/-! ## Collar operators -/

/-- Working at a collar of the wall. `c` is the width price,
`r` the tangential regularity rate. -/
structure Collar (D : Desk I (KV 4)) (r c : ℝ) : Prop where
  mesh : D.M = Mesh.cord r c (YardAt c)
  lined : D.Lined
  rate : r ∈ Set.Ioo 0 c
  fee : c ≤ wallFee

/-- Support extends radially. -/
def Wick (D : Desk I (KV 4)) (c : ℝ) : Prop :=
  ∀ ⦃i x y⦄, i ∈ D.P.s → x ∈ YardAt c → y ∈ YardAt c →
    ((i,setZ (z y) x) ∈ D.W ↔ (i,x) ∈ D.W)

/-- Real fields used in complex vector slots. -/
abbrev colorV (v : KV 4 → KV 4) (x : KV 4) : Waves.V :=
  fun j => KC.ofK (v x j)

/-- Real fields used in complex tensor slots. -/
abbrev colorM (g : KV 4 → Sq 4 K) (x : KV 4) : Waves.M :=
  (g x).map KC.ofK

/-- Coefficients of the matrix wave system. `g` is the principal matrix. -/
structure Coeff (Y : Type) [Bins Y] where
  g : KV 4 → Sq 4 K
  j : Fin 4 → Belt Y → Belt Y → KV 4 → KC
  k : Belt Y → Belt Y → KV 4 → KC

section
variable [Bins Y]

abbrev Coeff.yy (l : Coeff Y) (h : KV 4 → Y) : KV 4 → Y :=
  Waves.YY (colorM l.g) l.j l.k h

/-- Size and regularity of coefficients. -/
structure CollarBound (D : Desk I (KV 4)) (a : ℝ) (l : I → Coeff Y) : Prop where
  symm : D.On fun i x => ((l i).g x).IsSymm
  g : D.Has 0 fun i => (l i).g
  j (b r s) : D.Has (-a) fun i => (l i).j b r s
  k (r s) : D.Has (-2*a) fun i => (l i).k r s

end

/-- Nonzero normal-normal coefficient in the principal part. -/
abbrev Normal (D : Desk I (KV 4)) (g : I → KV 4 → Sq 4 K) :=
  Reciprocal D 0 fun i x => dr x ⬝ᵥ (g i x *ᵥ dr x)

/-- The two legs for the Cauchy problem for a wave at the wall.
Transport crosses the wall, and normal frequencies are separated. -/
structure Bounce (D : Desk I (KV 4)) (g : I → KV 4 → Sq 4 K)
    (φ : Bool → I → KV 4 → K) (μ : I → K)
    (θ : Bool → I → KV 4 → KV 4) (Δ : Bool → I → KV 4 → K) : Prop where
  pure (s) : Pure D g (φ s) μ (θ s) (Δ s)
  size (s) : D.On fun i x => Price 0 (θ s i x)
  slope (s j) : D.On fun i x => Price (-3*σG) (difZ (θ s i) x (Pi.single j 1))
  cross (s) : Reciprocal D 0 fun i x => dr x ⬝ᵥ (g i x *ᵥ θ s i x)
  gap : Reciprocal D 0 fun i x => dr x ⬝ᵥ (θ true i x - θ false i x)
  meet : D.Live fun i x => z x = 0 → φ true i x = φ false i x

section
variable [AddCommGroup Y] [SMul K Y] [Prices Y] [Bins Y]

/-- Unmodulated Cauchy problem. -/
def SoftWall (U : Set (KV 4)) (l : Coeff Y)
    (f : KV 4 → Y × Y × Y) (h : KV 4 → Y) : Prop :=
  (∀ x ∈ U, l.yy h x = (f x).1) ∧
  ∀ x ∈ U, z x = 0 → Cache.traceZ h x = (f x).2

/-- Modulated legs meeting the Cauchy data together.
The data are passed in as fields (their values off the wall are unused). -/
def PureWall [SMul KC Y] (U : Set (KV 4)) (l : Coeff Y) (φ : Bool → KV 4 → K)
    (f : KV 4 → (Bool → Y) × Y × Y) (h : KV 4 → Bool → Y) : Prop :=
  (∀ s, Phased U (φ s) l.yy (fun x => (f x).1 s) (fun x => h x s)) ∧
  ∀ x ∈ U, z x = 0 →
    Cache.traceZ (fun y => KC.wave (φ true y) • h y true) x +
    Cache.traceZ (fun y => KC.wave (φ false y) • h y false) x =
      KC.wave (φ true x) • (f x).2

end

/-! ## Exterior operators -/

/-- The part of a stage used for the exterior operators. -/
structure Exterior where
  b : Booth K
  g : KV 4 → Sq 4 K
  f : Fleet K
  e₀ : K
  e : K
  r : ℝ

namespace Exterior
variable (E : Exterior)

structure Ready : Prop where
  ground : Ground E.b E.g E.f E.e₀
  mem : E.e ∈ Set.Icc E.e₀ 1
  rate : E.r ∈ Set.Icc σG (3 * σG)

abbrev sea := Mesh.wall E.r (E.b.Sea E.e)

/-- Wave-symbol tests use the inverse compact metric. -/
abbrev inverse (_ : I) (x : KV 4) : Sq 4 K :=
  (E.g x)⁻¹

/-- Operators use the physical metric. -/
abbrev physical : KV 4 → Waves.M :=
  colorM (WAction.phys omega E.g)

end Exterior

/-- First-order noncharacteristic test. -/
structure Slice (D : Desk I (KV 4))
    (θ T : I → KV 4 → KV 4) : Prop where
  field : D.Has (-100 * σG) T
  reciprocal : Reciprocal D (-0.005) fun i x => θ i x ⬝ᵥ T i x

/-- Support for pure propagation. A window in q (on any number of
chords), omitting an inner layer near the wall. -/
def Curtain (D : Desk I (KV 4)) (E : Exterior) (t : Tilt) (s : Bool) : Prop :=
  ∃ h ∈ Set.Icc (0.2:K) 2, ∀ i ∈ D.P.s, ∃ L : Set K,
    (∀ q ∈ L, ∃ j, IntK j ∧ |q - E.b.center j| ≤ 0.9 * E.b.pitch) ∧
    ∀ x ∈ D.M.s, ((i,x) ∈ D.W ↔ (E.f.pen t).q s x ∈ L ∧ x ∉ Foam h)

/-- Normalized wave covector nearly that of a working pencil. -/
def Leading (D : Desk I (KV 4)) (E : Exterior) (t : Tilt) (s : Bool)
    (θ : I → KV 4 → KV 4) : Prop :=
  D.On fun i x => Price 0.010 (θ i x - (E.f.pen t).dq s x)

/-- A more local option, e.g. for Rack. -/
structure Patch (D : Desk I (KV 4)) (E : Exterior) : Prop where
  cozy : D.M.Cozy
  sub : D.M ≤ E.sea
  nonneg : 0 ≤ D.M.cost
  cost : D.M.cost ≤ wallFee

/-! ## Solvability -/

structure CollarKeys
    [AddCommGroup Y] [Module K Y] [Module KC Y] [Bins Y]
    [Prices Y] [Arcs Y] [Reps Y Y₀]
    (D : Desk I (KV 4)) (l : I → Coeff Y) : Prop where
  soft {r c a} :
    Collar D r c → Wick D c →
    a ∈ Set.Ioo 0 c → CollarBound D a l →
    Normal D (fun i => (l i).g) →
    Key D (fun i => SoftWall D.M.s (l i))
  pure {r φ μ θ Δ} :
    Collar D r wallFee → Wick D wallFee →
    CollarBound D (3*σG) l →
    Bounce D (fun i => (l i).g) φ μ θ Δ →
    Key D (fun i => PureWall D.M.s (l i) (fun s => φ s i))
  mixed {r φ μ θ ρ Δ} :
    Collar D r wallFee →
    CollarBound D (3*σG) l →
    Mixed D (fun i => (l i).g) φ μ θ ρ Δ →
    Key D (fun i => Phased D.M.s (φ i) (l i).yy)

structure ExteriorKeys (D : Desk I (KV 4)) (E : Exterior) : Prop where
  rack {φ μ θ T} :
    Patch D E →
    Mode D φ μ θ → Slice D θ T →
    Key D (fun i => Phased D.M.s (φ i) (Waves.Rack E.physical (colorV (T i))))
  axle {φ μ θ T} :
    Patch D E →
    Mode D φ μ θ → Slice D θ T →
    Key D (fun i => Phased D.M.s (φ i) (Waves.Axle E.physical (colorV (T i))))
  full : D.M = E.sea → Patch D E
  pure {φ μ θ Δ T t s} :
    D.M = E.sea →
    Pure D E.inverse φ μ θ Δ → Slice D θ T →
    Curtain D E t s → Leading D E t s θ →
    Key D (fun i => Phased D.M.s (φ i) (Waves.Aug E.physical (colorV (T i))))
  mixed {φ μ θ ρ Δ T} :
    Patch D E →
    Mixed D E.inverse φ μ θ ρ Δ → Slice D θ T →
    Key D (fun i => Phased D.M.s (φ i) (Waves.Aug E.physical (colorV (T i))))

end

/-- Single-mode solutions. -/
class Theory : Prop where
  optical [Zoom] {I I₀ : Type} [Reps I I₀]
      {D : Desk I (TS K)} (lined : D.Lined) (cozy : D.M.Cozy) (cost : D.M.cost ≤ wallFee)
      {V φ μ d} (test : Optical D V φ μ d) :
    Key D (fun i => Phased D.M.s (φ i) (Opt (V i)))

  collar [Zoom] {I I₀ Y Y₀ : Type} [Reps I I₀]
      [AddCommGroup Y] [Module K Y] [Module KC Y] [IsScalarTower K KC Y]
      [Prices Y] [Arcs Y] [Cart Y]
      [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
      [Bins Y] [Binned Y] [Racked Y]
      (D : Desk I (KV 4)) (l : I → Coeff Y) :
    CollarKeys D l

  exterior [Zoom] {I I₀ : Type} [Reps I I₀]
      {D : Desk I (KV 4)} {E : Exterior} (ready : E.Ready) (lined : D.Lined) :
    ExteriorKeys D E

/-! ## Auxiliary: transport along a pencil

This is the leading part of a wave operator at a pure mode.
-/

structure Carries [Zoom] {I I₀ Y Y₀ : Type} [Reps I I₀]
    [Reps Y Y₀] [Prices Y] [Arcs Y] [Zero Y] (D : Desk I (KV 4))
    (L : (KV 4 → Y) → (KV 4 → Y)) : Prop where
  solve {p f} : D.Runs p f →
    ∃ h, D.Runs (p - 0.0001) h ∧ ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, L (h i) x = f i x
  kernel {p h} : D.Runs p h → (∀ i ∈ D.P.s, ∀ x ∈ D.M.s, L (h i) x = 0) →
    ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, h i x = 0

class CarrierTheory : Prop where
  transports [Zoom] {I I₀ : Type} [Reps I I₀]
      {D : Desk I (KV 4)} {E : Exterior} {t s}
      (ready : E.Ready) (mesh : D.M = E.sea) (lined : D.Lined)
      (curtain : Curtain D E t s) :
    Carries D (Waves.trV E.physical (colorV ((E.f.pen t).dq s))) ∧
    Carries D (Waves.trM E.physical (colorV ((E.f.pen t).dq s)))

/-! ## Varying domains -/

variable [Zoom] {I I₀ J J₀ : Type} [Reps I I₀] [Reps J J₀] {j : J → I}

section
variable {X X₀ : Type} {D : Desk I X} {F : Desk J X}

namespace Desk

/-- Pull tests on D back to F. This includes narrowing the working domain,
re-indexing by j, and shrinking supports. -/
structure Pull (F : Desk J X) (D : Desk I X) (j : J → I) : Prop where
  pad : F.P.Map D.P j
  mesh : F.M ≤ D.M
  window : F.On fun i x => (j i,x) ∈ D.W
  reg : Set.MapsTo j F.Reg D.Reg

theorem Pull.on {R} (k : F.Pull D j) (h : D.On R) :
    F.On (fun i => R (j i)) :=
  fun i hi x hx hw => h _ (k.pad.maps hi) _ (k.mesh.1 hx) (k.window i hi x hx hw)

theorem Pull.live {R} (k : F.Pull D j) (h : D.Live R) :
    F.Live (fun i => R (j i)) :=
  fun i hi x hx hw => h _ (k.reg hi) _ (k.mesh.1 hx) (k.window i hi.1 x hx hw)

variable [Reps X X₀] [Arcs X]

theorem Pull.map (k : F.Pull D j) :
    (F.P.prod F.M.pad).Map (D.P.prod D.M.pad) (fun z => (j z.1,z.2)) :=
  (k.pad.comp .left).pair (Pad.Map.right.mono_right <| Mesh.pad_mono k.mesh)

theorem Pull.map_cut (k : F.Pull D j) :
    ((F.P.prod F.M.pad).cut F.W).Map ((D.P.prod D.M.pad).cut D.W) (fun z => (j z.1,z.2)) :=
  (k.map.mono_left Pad.cut_le).cut fun _ hz => k.window _ hz.1.1 _ hz.1.2 hz.2

theorem Pull.has {Y Y₀ : Type} [Reps Y Y₀] [Prices Y] [Arcs Y] {p} {f : I → X → Y}
    (k : F.Pull D j) (h : D.Has p f) :
    F.Has p (fun i => f (j i)) :=
  h.comp k.map_cut

end Desk

variable [Reps X X₀] [Arcs X]

theorem Reciprocal.pull {p a} (h : Reciprocal D p a) (k : F.Pull D j) :
    Reciprocal F p (fun i => a (j i)) :=
  ⟨k.on h.nonzero, k.has h.has⟩

theorem Tone.pull [Sub X] [Prices X] {φ μ} (h : Tone D φ μ) (k : F.Pull D j) :
    Tone F (fun i => φ (j i)) (fun i => μ (j i)) :=
  ⟨k.has h.scale, k.live h.valid⟩

end

theorem Optical.pull {D : Desk I (TS K)} {F : Desk J (TS K)}
    {V φ μ d} (h : Optical D V φ μ d) (k : F.Pull D j) :
    Optical F (fun i => V (j i)) (fun i => φ (j i)) (fun i => μ (j i)) (fun i => d (j i)) :=
  ⟨h.toTone.pull k, k.has h.velocity, k.has h.symbol, h.inverse.pull k, k.live h.exact_symbol⟩

section
variable {D : Desk I (KV 4)} {F : Desk J (KV 4)}

theorem Mode.pull {φ μ θ} (h : Mode D φ μ θ) (k : F.Pull D j) :
    Mode F (fun i => φ (j i)) (fun i => μ (j i)) (fun i => θ (j i)) :=
  ⟨h.toTone.pull k, k.has h.theta, k.live h.covector⟩

theorem Mixed.pull {g φ μ θ ρ Δ} (h : Mixed D g φ μ θ ρ Δ) (k : F.Pull D j) :
    Mixed F (fun i => g (j i)) (fun i => φ (j i)) (fun i => μ (j i))
      (fun i => θ (j i)) (fun i => ρ (j i)) (fun i => Δ (j i)) :=
  ⟨h.toMode.pull k, k.has h.spacing, k.has h.delta, h.inverse.pull k,
    k.live h.valid_spacing, k.live h.square⟩

theorem Pure.pull {g φ μ θ Δ} (h : Pure D g φ μ θ Δ) (k : F.Pull D j) :
    Pure F (fun i => g (j i)) (fun i => φ (j i)) (fun i => μ (j i))
      (fun i => θ (j i)) (fun i => Δ (j i)) :=
  ⟨h.toMode.pull k, k.has h.delta, k.live h.square⟩

theorem CollarBound.pull {Y : Type} [Bins Y] {a} {l : I → Coeff Y}
    (h : CollarBound D a l) (k : F.Pull D j) :
    CollarBound F a (fun i => l (j i)) :=
  ⟨k.on h.symm, k.has h.g, fun _ _ _ => k.has (h.j ..), fun _ _ => k.has (h.k ..)⟩

theorem Bounce.pull {g φ μ θ Δ} (h : Bounce D g φ μ θ Δ) (k : F.Pull D j) :
    Bounce F (fun i => g (j i)) (fun s i => φ s (j i)) (fun i => μ (j i))
      (fun s i => θ s (j i)) (fun s i => Δ s (j i)) :=
  ⟨fun s => (h.pure s).pull k, fun s => k.on (h.size s),
    fun s l => k.on (h.slope s l), fun s => (h.cross s).pull k, h.gap.pull k, k.live h.meet⟩

theorem Slice.pull {θ T} (h : Slice D θ T) (k : F.Pull D j) :
    Slice F (fun i => θ (j i)) (fun i => T (j i)) :=
  ⟨k.has h.field, h.reciprocal.pull k⟩

theorem Leading.pull {E t s θ} (h : Leading D E t s θ) (k : F.Pull D j) :
    Leading F E t s (fun i => θ (j i)) :=
  k.on h

theorem Curtain.pull {E t s} (h : Curtain D E t s) (k : F.Pull D j)
    (full : ∀ i ∈ F.P.s, ∀ x ∈ F.M.s, (j i,x) ∈ D.W → (i,x) ∈ F.W) :
    Curtain F E t s := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun i hi => ?_⟩
  obtain ⟨L, l, m⟩ := h _ (k.pad.maps hi)
  exact ⟨L,l,fun x hx => Iff.trans ⟨k.window i hi x hx, full i hi x hx⟩ (m x (k.mesh.1 hx))⟩

end

/-! ## Writing out operators

These forms are suited to applying facts known for linear differential
operators (`Cooks`).
-/

theorem expandKV {n} (v : KV n) : ∑ i, v i • Pi.single i 1 = v := by
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

theorem expandTS (v : TS K) :
    v.1 • (1,0,0) +
    (∑ i, v.2.1 i • (0,Pi.single i 1,0)) +
    (∑ i, v.2.2 i • (0,0,Pi.single i 1)) = v := by
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_const_zero, expandKV, add_zero, zero_add]

theorem opt_eq [ArcTheory] {h : TS K → KC} {x} (hh : HolAt h x) (V : TS K → TS K) :
    Opt V h x = difZ h x (V x) := by
  rw [← expandTS (V x)]
  simp only [Opt, hh.difZ_dir_add, hh.difZ_dir_sum, hh.difZ_dir_smul]

private theorem single_price {n} (j : Fin n) : Price 0 (Pi.single j 1 : KV n) := by
  apply price_pi_iff.mpr
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private theorem cast_smul (r : K) (z : KC) : r • z = KC.ofK r * z := by
  exact Algebra.smul_def _ _

omit [Reps I I₀] in
theorem cooks_opt {o : Oven I (TS K)} {p : ℝ} {V : I → TS K → TS K}
    (ht : o.Holds p fun i x => KC.ofK (V i x).1)
    (hx : ∀ j, o.Holds p fun i x => KC.ofK ((V i x).2.1 j))
    (hy : ∀ j, o.Holds p fun i x => KC.ofK ((V i x).2.2 j)) :
    Cooks o (p - o.cost) (fun i => Opt (V i)) := by
  have d (v : TS K) (hv : Price 0 v) :
      Mixes o (0 - o.cost) (fun _ (h : TS K → KC) x => difZ h x v) :=
    Mixes.diff (.input ()) hv
  rw [show p - o.cost = p + (0 - o.cost) by ring]
  apply Cooks.kc.mpr
  unfold Opt
  simp only [cast_smul]
  refine .add (.add (.mul ht (d _ (.pair .one (.pair .zero .zero)))) ?_) ?_
  · exact .sum fun j => .mul (hx j) (d _ (.pair .zero (.pair (single_price j) .zero)))
  · exact .sum fun j => .mul (hy j) (d _ (.pair .zero (.pair .zero (single_price j))))

variable {Y : Type} [Bins Y]

/-- Variant of `Cache.traceZ` on complex payloads, suitable for
generic differential-operator arguments. -/
def cookTrace (h : KV 4 → Y) (x : KV 4) : Y × Y :=
  (h x, rebin (fun i => ∑ j, KC.ofK (-dr x j) *
    difZ (fun y => bin i (h y)) x (Pi.single j 1)))

omit [Reps I I₀] in
theorem cooks_trace {o : Oven I (KV 4)}
    (cost : 0 ≤ o.cost)
    (coeff : ∀ j, o.Holds 0 fun _ x => KC.ofK (-dr x j)) :
    Cooks o (-o.cost) (fun _ (h : KV 4 → Y) => cookTrace h) := by
  rintro (i|i)
  · exact Mixes.mono (.input i) (neg_nonpos.mpr cost)
  · simp only [bin_inr, cookTrace, Bins.bin_rebin]
    rw [show -o.cost = 0 + (0 - o.cost) by ring]
    exact .sum fun j => .mul (coeff j) (.diff (.input i) (single_price j))

variable [AddCommGroup Y] [Module K Y] [Module KC Y]
variable [Prices Y] [Arcs Y] [Cart Y] [IsScalarTower K KC Y] [Binned Y]

theorem cookTrace_eq [ArcTheory] {h : KV 4 → Y} {x} (hh : HolAt h x) :
    cookTrace h x = Cache.traceZ h x := by
  refine Prod.ext rfl ?_
  apply bin_ext
  intro i
  let L : Y →ₗ[K] KC := { toFun := bin i, map_add' := bin_add i, map_smul' := bin_smulk i }
  simp only [cookTrace, Cache.traceZ, Bins.bin_rebin]
  change ∑ j, _ * difZ (fun y => L (h y)) _ _ = L _
  rw [← expandKV (-dr x)]
  simp only [hh.difZ_linear, hh.difZ_dir_sum, hh.difZ_dir_smul, map_sum, map_smul, cast_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono
