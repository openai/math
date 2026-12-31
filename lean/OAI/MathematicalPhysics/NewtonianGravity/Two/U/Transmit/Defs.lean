module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

import Mathlib.Tactic.IrreducibleDef

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

open Symp Filter Set
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {P Z : Type}

abbrev M (Z : Type) := Z × Z ≃ Z × Z

abbrev Op (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  Z →L[ℝ] Z

/-- Generating relation for a pair `v` of momenta over the positions `x`. -/
def Spans (f : Z × Z → Z × Z) (x v : Z × Z) : Prop :=
  f (x.1, v.1) = (x.2, v.2)

/-- Orient a map. -/
def either (b : Bool) (f : M Z) : M Z :=
  match b with
  | false => f
  | true => f.symm

/-- Data for a station (stable or unstable). -/
structure Station (P Z : Type) where
  g : P → M Z
  v : P → Z → Z

def Station.point (A : Station P Z) (p : P) (x : Z) : Z × Z :=
  A.g p (x, A.v p x)

/-- Data for an intermediate connector. -/
structure Connector (P Z : Type) where
  g : P → M Z
  stable : P → Z → Z
  unstable : P → Z → Z
  q : Z

def Connector.st (C : Connector P Z) : Station P Z :=
  ⟨C.g, C.stable⟩

def Connector.un (C : Connector P Z) : Station P Z :=
  ⟨C.g, C.unstable⟩

/-- Data for a saddle. -/
structure Saddle (P Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  p0 : P
  f : P → M Z
  o : P → Z × Z
  L : P → Op (Z × Z)
  d : P → Op Z
  r : ℝ

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Mixed derivative of a generating section of momenta. -/
def cross (v : Z × Z → Z × Z) (x : Z × Z) : Op Z :=
  fderiv ℝ (fun y => (v (x.1, y)).1) x.2

/-- An analytic generating section at `x`. -/
structure Generates (f v : Z × Z → Z × Z) (x : Z × Z) : Prop where
  differentiable : Differentiable ℝ f
  preserves (z : Z × Z) : Preserves (canon Z) (canon Z) (fderiv ℝ f z)
  smooth : ContDiffAt ℝ ω v x
  germ : ∀ᶠ y in 𝓝 x, Spans f y (v y)

def Connector.gap (C : Connector P Z) (p : P) (x : Z) : Z :=
  C.stable p x - C.unstable p x

variable (S : Saddle P Z)

/-- Iterated map between station frames. -/
def passage (A B : Station P Z) (n : ℕ) (p : P) : Z × Z → Z × Z :=
  (B.g p).symm ∘ (S.f p)^[n] ∘ (A.g p)

def saddleOrbit (b : Bool) (A : Station P Z) (p : P) (x : Z) (n : ℕ) : Z × Z :=
  (either b (S.f p))^[n] (A.point p x)

section

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family of canonical transformations, jointly analytic at every point
above the reference parameter. -/
structure Family (p0 : P) (g : P → M Z) : Prop where
  chart : ∀ᶠ p in 𝓝 p0, IsChart (canon Z) (canon Z) (g p) 1
  smooth (z : Z × Z) : ContDiffAt ℝ ω (fun x : P × Z × Z => g x.1 x.2) (p0, z)

/-- `A` is a stable (`b = false`) or unstable (`b = true`) branch
at `x`: all sufficiently deep iterates are close to the reference
fixed point if the parameters are close enough too. `BranchInfo.orbit`
upgrades this to actual convergence at nearby parameters. -/
structure Branch (b : Bool) (A : Station P Z) (x : Z) : Prop where
  family : Family S.p0 A.g
  smooth : ContDiffAt ℝ ω (Function.uncurry A.v) (S.p0, x)
  tendsto : Tendsto
    (fun z : ℕ × P × Z => saddleOrbit S b A z.2.1 z.2.2 z.1)
    (atTop ×ˢ 𝓝 (S.p0, x)) (𝓝 (S.o S.p0))

abbrev StableAt := Branch S false

abbrev UnstableAt := Branch S true

/-- The two branches meet transversely. -/
structure Transverse (C : Connector P Z) : Prop where
  stable : StableAt S C.st C.q
  unstable : UnstableAt S C.un C.q
  zero : C.gap S.p0 C.q = 0
  invertible : (fderiv ℝ (C.gap S.p0) C.q).IsInvertible

variable [CompleteSpace Z]

/-- The adjoint on endomorphisms (wrapper to keep expressions small). -/
abbrev adj (A : Op Z) : Op Z := A.adjoint

/-- Canonical frame reducing the derivative at a fixed point to block form. -/
structure Frame (f : M Z) (o : Z × Z) (L : Op (Z × Z)) (d : Op Z) : Prop where
  fixed : f o = o
  preserves : Preserves (canon Z) (canon Z) L
  intertwine (x y : Z) :
    fderiv ℝ f o (L (x, adj d y)) = L (d x, y)

/-- Hypotheses on the saddle data. -/
structure Valid : Prop where
  family : Family S.p0 S.f
  smooth_o : ContDiffAt ℝ ω S.o S.p0
  smooth_L : ContDiffAt ℝ ω S.L S.p0
  smooth_d : ContDiffAt ℝ ω S.d S.p0
  frame : ∀ᶠ p in 𝓝 S.p0, Frame (S.f p) (S.o p) (S.L p) (S.d p)
  pos : 0 < S.r
  lt : S.r < 1
  scale (x : Z) : ‖S.d S.p0 x‖ = S.r * ‖x‖

end

/-! ## Amplitudes -/

/-- Stable or unstable inclusion in the frame coordinates. -/
def axis (b : Bool) (x : Z) : Z × Z :=
  match b with
  | false => (x, 0)
  | true => (0, x)

def pr (b : Bool) (x : Z × Z) : Z :=
  match b with
  | false => x.1
  | true => x.2

section
variable [CompleteSpace Z]

/-- Contracting block in the given direction. -/
def blockD (b : Bool) (p : P) : Op Z :=
  match b with
  | false => S.d p
  | true => adj (S.d p)

/-- Stable or unstable amplitude: the leading coefficient of the orbit
in the saddle frame. -/
irreducible_def amp (b : Bool) (A : Station P Z) (p : P) (x : Z) : Z :=
  limUnder atTop fun n : ℕ =>
    ((blockD S b p).inverse ^ n)
      (pr b ((S.L p).inverse (saddleOrbit S b A p x n - S.o p)))

def ampD (b : Bool) (A : Station P Z) (p : P) (x : Z) : Op Z :=
  fderiv ℝ (amp S b A p) x

/-- Leading correction in the station passage. -/
def interaction (A B : Station P Z) (n : ℕ) (p : P) (x : Z × Z) : Z × Z :=
  (adj (ampD S false A p x.1) (adj (S.d p ^ n) (amp S true B p x.2)),
   -adj (ampD S true B p x.2) ((S.d p ^ n) (amp S false A p x.1)))

/-- Transmission through a transverse connector. -/
def beta (C : Connector P Z) : Op Z :=
  -((ampD S true C.un S.p0 C.q).comp
    ((fderiv ℝ (C.gap S.p0) C.q).inverse.comp
      (adj (ampD S false C.st S.p0 C.q))))

end

/-! ## Canonical selectors

We give explicit conventions to make all choices pointwise (independent
of centers), e.g. so the same functions can be used in local results
and in results on compact sets.

The definitions below do not by themselves give existence, regularity or
the asymptotic formulas; those are conclusions of the transmission theorem.
-/

namespace Choice

open Classical in
/-- Used when `R` increases with radius; returns the unique point satisfying
`R` at any radius where such a unique point exists. -/
def pick {X : Type} [Zero X] (R : ℝ → X → Prop) : X :=
  if h : ∃ x, ∃ r, R r x ∧ ∀ y, R r y → y = x then h.choose else 0

/-- The endpoint momentum is near its reference-position value, and the
orbit shadows the reference orbit to some tolerance `r` on `J`. -/
def Shadows (b : Bool) (g : P → M Z) (v : Z → Z) (p : P) (x : Z)
    (J : Set ℕ) (r : ℝ) (w : Z) : Prop :=
  dist w (v x) < r ∧
    ∀ j ∈ J, dist ((either b (S.f p))^[j] (g p (x, w)))
      ((either b (S.f S.p0))^[j] (g S.p0 (x, v x))) < r

/-- Shadow both reference orbits (each on one half passage). -/
def Joins (A B : Station P Z) (n : ℕ) (p : P) (x : Z × Z) (r : ℝ) (w : Z × Z) : Prop :=
  Spans (passage S A B n p) x w ∧
    Shadows S false A.g (A.v S.p0) p x.1 (Iic (n / 2)) r w.1 ∧
    Shadows S true B.g (B.v S.p0) p x.2 (Iic (n / 2)) r w.2

end Choice

irreducible_def continued (b : Bool) (g : P → M Z) (v : Z → Z) (p : P) (x : Z) : Z :=
  Choice.pick (Choice.Shadows S b g v p x univ)

/-- Continuation of a reference-parameter station. -/
def continuation (b : Bool) (g : P → M Z) (v : Z → Z) : Station P Z :=
  ⟨g, continued S b g v⟩

/-- Passage with one dwell. -/
irreducible_def link (A B : Station P Z) (n : ℕ) (p : P) (x : Z × Z) : Z × Z :=
  Choice.pick (Choice.Joins S A B n p x)

namespace Choice

/-- Momentum at connector (right link minus left link). -/
def mismatch (A : Station P Z) (C : Connector P Z) (B : Station P Z)
    (n : ℕ) (p : P) (x : Z × Z) (y : Z) : Z :=
  (link S C.st B n p (y, x.2)).1 - (link S A C.un n p (x.1, y)).2

def bridge (A : Station P Z) (C : Connector P Z) (B : Station P Z)
    (n : ℕ) (p : P) (x : Z × Z) : Z :=
  rootNear (mismatch S A C B n p x) C.q

end Choice

/-- Passage with two dwells, via `C`. -/
irreducible_def double (A : Station P Z) (C : Connector P Z) (B : Station P Z)
    (n : ℕ) (p : P) (x : Z × Z) : Z × Z :=
  let y := Choice.bridge S A C B n p x
  ((link S A C.un n p (x.1, y)).1, (link S C.st B n p (y, x.2)).2)

/-! ## Statements -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Some common conclusions for passages with one and two dwells. -/
structure PassageLimit (A B : Station P Z) (x y : Z) (t : ℕ → ℕ)
    (v : ℕ → P → Z × Z → Z × Z) : Prop where
  gen : ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
    Generates (passage S A B (t z.1) z.2.1) (v z.1 z.2.1) z.2.2
  conv : CConv ω atTop (S.p0, x, y) (fun n z => v n z.1 z.2)
    (fun z => (A.v z.1 z.2.1, B.v z.1 z.2.2))
  rate {c : ℝ} (hc : S.r < c) (hc' : c < 1) :
    CConv ω atTop (S.p0, x, y)
      (fun n z => (c ^ n)⁻¹ • (v n z.1 z.2 - (A.v z.1 z.2.1, B.v z.1 z.2.2))) (fun _ => 0)

/-- Action of a symmetry or reversor on station coordinates. -/
structure Mirror (P Z : Type) where
  h : P → Z × Z → Z × Z
  pos : Z → Z
  mom : Z → Z

structure Acts (b : Bool) (R : Mirror P Z) : Prop where
  continuous : ContinuousAt (Function.uncurry R.h) (S.p0, S.o S.p0)
  intertwine : ∀ᶠ p in 𝓝 S.p0, ∀ z, R.h p (S.f p z) = either b (S.f p) (R.h p z)
  pos : Continuous R.pos
  mom : Continuous R.mom

structure Mirrors (R : Mirror P Z) (b b' : Bool) (A : Station P Z) (x : Z)
    (A' : Station P Z) : Prop where
  src : Branch S b A x
  tgt : Branch S b' A' (R.pos x)
  station : ∀ᶠ p in 𝓝 S.p0, ∀ z, R.h p (A.g p z) = A'.g p (R.pos z.1, R.mom z.2)
  center : R.mom (A.v S.p0 x) = A'.v S.p0 (R.pos x)

structure MirrorsConnector (R : Mirror P Z) (C C' : Connector P Z) : Prop where
  src : Transverse S C
  tgt : Transverse S C'
  station : ∀ᶠ p in 𝓝 S.p0, ∀ z, R.h p (C.g p z) = C'.g p (R.pos z.1, R.mom z.2)
  position : R.pos C.q = C'.q
  center : R.mom (C.stable S.p0 C.q) = C'.stable S.p0 C'.q

variable [CompleteSpace Z]

structure BranchInfo (b : Bool) (A : Station P Z) (x : Z) : Prop where
  nearby : ∀ᶠ y in 𝓝 x, Branch S b A y
  amp_smooth : ContDiffAt ℝ ω (Function.uncurry (amp S b A)) (S.p0, x)
  amp_invertible : (ampD S b A S.p0 x).IsInvertible
  limit : ∀ᶠ z : P × Z in 𝓝 (S.p0, x), Tendsto
    (fun n => ((blockD S b z.1).inverse ^ n)
      (pr b ((S.L z.1).inverse (saddleOrbit S b A z.1 z.2 n - S.o z.1))))
    atTop (𝓝 (amp S b A z.1 z.2))
  amp_eq_zero : amp S b A S.p0 x = 0 ↔ A.point S.p0 x = S.o S.p0
  symmetric : ∀ᶠ z : P × Z in 𝓝 (S.p0, x),
    adj (fderiv ℝ (A.v z.1) z.2) = fderiv ℝ (A.v z.1) z.2
  orbit : CConv ω atTop (S.p0, x) (fun n z => saddleOrbit S b A z.1 z.2 n)
    (fun z => S.o z.1)
  orbit_base (h : S.d S.p0 = S.r • 1) :
    CConv ω atTop x
      (fun n y => (S.r ^ n)⁻¹ • (saddleOrbit S b A S.p0 y n - S.o S.p0))
      (fun y => S.L S.p0 (axis b (amp S b A S.p0 y)))
  unique {ι : Type} {l : Filter ι} {p : ι → P} {q w : ι → Z}
      (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 x))
      (hw : Tendsto w l (𝓝 (A.v S.p0 x)))
      (ht : Tendsto (fun z : ℕ × ι =>
        (either b (S.f (p z.2)))^[z.1] (A.g (p z.2) (q z.2, w z.2)))
        (atTop ×ˢ l) (𝓝 (S.o S.p0))) :
    ∀ᶠ i in l, w i = A.v (p i) (q i)

/-- A single passage: (U:link), stated for momenta. Range of rates
`r < c < 1`: error little-oh of `(cⁿ)²`, enough even for the focus
calculations with leading-term cancellation. -/
structure LinkInfo (A : Station P Z) (x : Z) (B : Station P Z) (y : Z) :
    Prop extends PassageLimit S A B x y id (link S A B) where
  expansion {c : ℝ} (hc : S.r < c) (hc' : c < 1) :
    CConv ω atTop (S.p0, x, y)
      (fun n z => ((c ^ n) ^ 2)⁻¹ •
        (link S A B n z.1 z.2 - (A.v z.1 z.2.1, B.v z.1 z.2.2) - interaction S A B n z.1 z.2))
      (fun _ => 0)

/-- A two-link passage: mixed Hessian on the product scale.
Needed only when the stable block at the reference is positive scalar,
and with parameters so close that normalized powers still tend to 1. -/
structure DoubleInfo (A : Station P Z) (x : Z) (C : Connector P Z) (B : Station P Z) (y : Z) :
    Prop extends PassageLimit S A B x y (fun n => 2 * n) (double S A C B) where
  mixed (h : S.d S.p0 = S.r • 1)
      {ι : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → P}
      (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 S.p0))
      (hr : Tendsto (fun i => (n i : ℝ) * ‖p i - S.p0‖) l (𝓝 0)) :
    CConv ω l (x, y)
      (fun i z => (S.r ^ (2 * n i))⁻¹ • cross (double S A C B (n i) (p i)) z)
      (fun z => (adj (ampD S false A S.p0 z.1)).comp
        ((beta S C).comp (ampD S true B S.p0 z.2)))

/-- Transmission theorem at saddle `S`. -/
structure TransmissionAt : Prop where
  branch {b A x} (ha : Branch S b A x) : BranchInfo S b A x
  continue_branch {b : Bool} {g : P → M Z} {v : Z → Z} {x : Z} {K : ℝ}
      (hg : Family S.p0 g) (hl : ∀ᶠ y in 𝓝 x, dist (v y) (v x) ≤ K * dist y x)
      (ht : Tendsto (fun z : ℕ × Z =>
        (either b (S.f S.p0))^[z.1] (g S.p0 (z.2, v z.2)))
        (atTop ×ˢ 𝓝 x) (𝓝 (S.o S.p0))) :
    Branch S b (continuation S b g v) x ∧
      (continuation S b g v).v S.p0 =ᶠ[𝓝 x] v
  amp_transport {b A x B y} (ha : Branch S b A x) (hb : Branch S b B y)
      (n : ℕ) (h : saddleOrbit S b A S.p0 x n = B.point S.p0 y) :
    (blockD S b S.p0 ^ n) (amp S b A S.p0 x) = amp S b B S.p0 y
  single {A x B y} (ha : StableAt S A x) (hb : UnstableAt S B y) :
    LinkInfo S A x B y
  via {A x C B y} (ha : StableAt S A x) (hc : Transverse S C) (hb : UnstableAt S B y) :
    DoubleInfo S A x C B y
  mirror_branch {r R b A x A'} (h : Acts S r R) (ha : Mirrors S R b (r ^^ b) A x A') :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, x), A'.v z.1 (R.pos z.2) = R.mom (A.v z.1 z.2)
  link_comm {R A x A' B y B'} (h : Acts S false R)
      (ha : Mirrors S R false false A x A')
      (hb : Mirrors S R true true B y B') :
    ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      link S A' B' z.1 z.2.1 (R.pos z.2.2.1, R.pos z.2.2.2) =
        let w := link S A B z.1 z.2.1 z.2.2
        (R.mom w.1, R.mom w.2)
  link_rev {R A x A' B y B'} (h : Acts S true R)
      (ha : Mirrors S R false true A x A')
      (hb : Mirrors S R true false B y B') :
    ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      link S B' A' z.1 z.2.1 (R.pos z.2.2.2, R.pos z.2.2.1) =
        let w := link S A B z.1 z.2.1 z.2.2
        (R.mom w.2, R.mom w.1)
  double_comm {R A x A' C C' B y B'} (h : Acts S false R)
      (ha : Mirrors S R false false A x A')
      (hc : MirrorsConnector S R C C')
      (hb : Mirrors S R true true B y B') :
    ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      double S A' C' B' z.1 z.2.1 (R.pos z.2.2.1, R.pos z.2.2.2) =
        let w := double S A C B z.1 z.2.1 z.2.2
        (R.mom w.1, R.mom w.2)
  double_rev {R A x A' C C' B y B'} (h : Acts S true R)
      (ha : Mirrors S R false true A x A')
      (hc : MirrorsConnector S R C C')
      (hb : Mirrors S R true false B y B') :
    ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      double S B' C' A' z.1 z.2.1 (R.pos z.2.2.2, R.pos z.2.2.1) =
        let w := double S A C B z.1 z.2.1 z.2.2
        (R.mom w.2, R.mom w.1)

/-- Extension from reference saddle data. -/
structure FrameExtension : Prop where
  extend {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
      {p0 : P} {f : P → M Z} {x : Z × Z} {L₀ : Op (Z × Z)} {d₀ : Op Z} {r : ℝ}
      (hf : Family p0 f) (h : Frame (f p0) x L₀ d₀) (h₀ : 0 < r) (h₁ : r < 1)
      (hs : ∀ v, ‖d₀ v‖ = r * ‖v‖) :
    ∃ (o : P → Z × Z) (L : P → Op (Z × Z)) (d : P → Op Z),
      o p0 = x ∧ L p0 = L₀ ∧ d p0 = d₀ ∧ Valid ⟨p0, f, o, L, d, r⟩

/-- Main transmission theorem. -/
structure Transmission : Prop extends FrameExtension where
  forSaddle {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
      {S : Saddle P Z} (h : Valid S) :
    TransmissionAt S

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

open Filter Set Symp
open scoped ContDiff Topology

variable {P Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  (S : Saddle P Z)

/-- End components of a dwell in coordinates
`w`. Input pair `(s₀,uₙ)`, output pair `(u₀,sₙ)`. -/
def Dwell (w : P → Z × Z → Z × Z) (U : Set (Z × Z)) (n : ℕ) (p : P) (x y : Z × Z) : Prop :=
  (S.f p)^[n] (w p (x.1, y.1)) = w p (y.2, x.2) ∧
    ∀ i ≤ n, (S.f p)^[i] (w p (x.1, y.1)) ∈ U

def linearDwell (n : ℕ) (p : P) (x : Z × Z) : Z × Z :=
  (adj (S.d p ^ n) x.2, (S.d p ^ n) x.1)

/-- Dwell solution near zero, staying in `U`. -/
structure DwellSolution (w : P → Z × Z → Z × Z) (U : Set (Z × Z)) (c : ℝ)
    (dwell : ℕ → P → Z × Z → Z × Z) : Prop where
  exists_dwell : ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, 0),
    Dwell S w U z.1 z.2.1 z.2.2 (dwell z.1 z.2.1 z.2.2)
  unique : ∃ V ∈ 𝓝 (S.o S.p0),
    ∀ᶠ z : ℕ × P × (Z × Z) × (Z × Z) in atTop ×ˢ 𝓝 (S.p0, 0, 0),
      Dwell S w V z.1 z.2.1 z.2.2.1 z.2.2.2 →
        z.2.2.2 = dwell z.1 z.2.1 z.2.2.1
  error : CConv ω atTop (S.p0, 0)
    (fun n z => ((c ^ n) ^ 2)⁻¹ • (dwell n z.1 z.2 - linearDwell S n z.1 z.2)) (fun _ => 0)

/-- Local coordinates (`w` to world, `u` to coordinates). -/
structure LocalAxes (w u : P → Z × Z → Z × Z) : Prop where
  smooth_w : ContDiffAt ℝ ω (Function.uncurry w) (S.p0, 0)
  smooth_u : ContDiffAt ℝ ω (Function.uncurry u) (S.p0, S.o S.p0)
  center : ∀ᶠ p in 𝓝 S.p0, w p 0 = S.o p ∧ fderiv ℝ (w p) 0 = S.L p
  wu : ∀ᶠ z : P × Z × Z in 𝓝 (S.p0, S.o S.p0), w z.1 (u z.1 z.2) = z.2
  uw : ∀ᶠ z : P × Z × Z in 𝓝 (S.p0, 0), u z.1 (w z.1 z.2) = z.2
  canonical : ∀ᶠ z : P × Z × Z in 𝓝 (S.p0, S.o S.p0),
    Preserves (canon Z) (canon Z) (fderiv ℝ (u z.1) z.2)
  linear (b : Bool) : ∀ᶠ z : P × Z in 𝓝 (S.p0, 0),
    either b (S.f z.1) (w z.1 (axis b z.2)) =
      w z.1 (axis b (blockD S b z.1 z.2))
  stable (b : Bool) : ∃ V ∈ 𝓝 (S.o S.p0),
    ∀ᶠ z : P × Z × Z in 𝓝 (S.p0, S.o S.p0),
      (∀ n : ℕ, (either b (S.f z.1))^[n] z.2 ∈ V) → pr (!b) (u z.1 z.2) = 0

structure HasLocalChart (w u : P → Z × Z → Z × Z) : Prop extends LocalAxes S w u where
  dwell (U : Set (Z × Z)) (hU : U ∈ 𝓝 (S.o S.p0)) (c : ℝ) (hc : S.r < c) (hc' : c < 1) :
    ∃ dwell, DwellSolution S w U c dwell

structure LocalDwell : Prop extends FrameExtension where
  chart {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
      {S : Saddle P Z} (h : Valid S) :
    ∃ w u, HasLocalChart S w u

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit
