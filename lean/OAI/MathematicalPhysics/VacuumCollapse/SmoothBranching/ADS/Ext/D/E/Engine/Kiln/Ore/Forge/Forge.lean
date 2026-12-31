module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnOreLow

/-!
# Carrier estimates at one transaction

For leading pilots in F D5, D7, D8, D10.

All on one slot, so just the raw fields of the coefficient responses are
needed; gauge and tests characterize the equations. This file separates
analysis of these equations (boosting, Ward identities, hierarchy and
leading evaluations) from how the carrier arises in the slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Elastic.Taylor Elastic.Taylor.Oven Raw
open scoped Classical Matrix

variable {σ : Type}

section
variable [Zoom]

abbrev z := SW.Vec KC
abbrev cvec (p : K4) : z := KC.ofK ∘ p

structure Space where
  S : Set K4
  g : MF
  Λ : KC

namespace Space

abbrev Hz := K4 → K4

variable (s : Space)

def der (p : Hz) (i : Fin 4) (f : MF) (x : K4) : KM :=
  difZ f x (Pi.single i 1) + (KC.I * ↑(p x i)) • f x

def lin (p : Hz) (f : MF) : MF := fun x =>
  EE.linDensity s.Λ (vol s.g x) (s.g x) (s.g x)⁻¹
    (fun i => der 0 i s.g x)
    (fun i j => der 0 i (der 0 j s.g) x)
    (f x)
    (fun i => der p i f x)
    (fun i j => der p i (der p j f) x)

def div (p : Hz) (f : MF) (x : K4) : z :=
  EE.divDen (EE.christ (s.g x)⁻¹ (fun i => der 0 i s.g x)) (f x)
    (fun i => der p i f x)

def bendOn (p : Hz) (h : MF) (F : KM) (x : K4) : z :=
  let Γ := EE.linChrist (s.g x)⁻¹ (fun i => der 0 i s.g x)
    (h x) (fun i => der p i h x)
  fun k => ∑ i, ∑ j, Γ k i j * F i j

end Space

/-- Response on the slot. Ignore empty-set values of y and F. -/
structure Bar (σ : Type) extends Space where
  p : σ → Space.Hz
  y : Finset σ → MF
  F : Finset σ → MF

namespace Bar
variable (b : Bar σ)
abbrev Hz (I : Finset σ) := ∑ i ∈ I, b.p i
abbrev op (I : Finset σ) := b.lin (b.Hz I) (b.y I)
abbrev pre (I : Finset σ) := b.F I - b.op I
abbrev Solves (I : Finset σ) := Set.EqOn (b.F I) 0 b.S

variable [Finite σ]

def src (I : Finset σ) : MF :=
  let f J := if J = ∅ then b.g else if J ⊂ I then b.y J else 0
  let d J := Space.der (b.Hz J)
  fun x =>
    cook b.Λ (vol b.g x) (fun J => f J x)
      (fun i J => d J i (f J) x)
      (fun i j J => d J i (d J j (f J)) x) I

/-- Identities including the Ward identity for a missing-leg system;
or when all lower coefficients satisfy their full equations, also a
Ward identity for just the source. -/
structure Equations : Prop where
  pre_eq {I} (hi : I.Nonempty) : Set.EqOn (b.pre I) (b.src I) b.S
  single (i) : Set.EqOn (b.F {i}) (b.op {i}) b.S
  ward {I} (hn : 2 ≤ I.card)
    (h : ∀ J, J ⊆ I → J.Nonempty → J.card + 2 ≤ I.card → b.Solves J)
    (x) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.F I) x +
      ∑ i ∈ I, b.bendOn (b.p i) (b.y {i}) (b.F (I.erase i) x) x = 0
  div {I} (hi : I.Nonempty)
    (h : ∀ J, J ⊂ I → J.Nonempty → b.Solves J) (x) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.F I) x = 0
  div_pre {I} (hi : I.Nonempty)
    (h : ∀ J, J ⊂ I → J.Nonempty → b.Solves J) (x) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.pre I) x = 0
  pre_symm {I} (hi : I.Nonempty) (x) (hx : x ∈ b.S) : (b.pre I x).IsSymm
end Bar

/-! ### Boosting and stripping -/

structure Frame where
  φ : K4 → K4
  J : K4 → SW.Mat K
  g : MF
  u : K
  Λ : KC

namespace Frame
variable (c : Frame)
abbrev jac (x) := (c.J x).map KC.ofK

def metric (y : MF) (x : K4) : KM :=
  (KC.ofK c.u ^ 2)⁻¹ • ((c.jac x)ᵀ * y (c.φ x) * c.jac x)

def density (F : MF) (x : K4) : KM :=
  KC.ofK |(c.J x).det| • ((c.jac x)⁻¹ * F (c.φ x) * (c.jac x)⁻¹ᵀ)

structure Smooth (y : MF) (x : K4) : Prop where
  hol : HolAt y (c.φ x)
  symm : NearZ (c.φ x) {p | (y p).IsSymm}

structure Fits (s : Space) : Prop where
  wide : WideZ s.S
  unit : c.u ≠ 0
  hol (x) (hx : x ∈ s.S) : HolAt c.φ x
  dif (x) (hx : x ∈ s.S) (v) : difZ c.φ x v = c.J x *ᵥ v
  det (x) (hx : x ∈ s.S) : (c.J x).det ≠ 0
  gauge (x) (hx : x ∈ s.S) : c.Smooth c.g x
  negative (x) (hx : x ∈ s.S) : ((c.g (c.φ x)).det).re < 0
  vacuum (x) (hx : x ∈ s.S) : E c.Λ c.g (c.φ x) = 0
  bg : Set.EqOn s.g (c.metric c.g) s.S
  lam : s.Λ = KC.ofK c.u ^ 2 * c.Λ

end Frame

abbrev Φ := K4 → K

structure Space.Chord (s : Space) (p : Hz) (t : Φ) : Prop where
  hol (x) (hx : x ∈ s.S) : HolAt t x
  grad (x) (hx : x ∈ s.S) (v) : difZ t x v = p x ⬝ᵥ v

def Space.Sounds (s : Space) (t : Φ) (y y' : MF) : Prop :=
  ∀ x ∈ s.S, KC.phase (t x) • y x = y' x

namespace Frame
variable (c : Frame)
def push [Finite σ] (Y : Finset σ → MF) (I : Finset σ) : MF :=
  let g := Series.squarefree Y
  EE.Formal.density (Series.C c.Λ) (EE.Formal.vol g (vol (g 0))) g (MI.mark I)

structure Strikes [Finite σ] (b : Bar σ) (Y : Finset σ → MF) (t : σ → Φ) : Prop where
  fits : c.Fits b.toSpace
  smooth (I x) (hx : x ∈ b.S) : c.Smooth (Y I) x
  dc : Y ∅ = c.g
  chord (i) : b.Chord (b.p i) (t i)
  metric {I} (hn : I.Nonempty) :
    b.Sounds (∑ i ∈ I, t i) (b.y I) (c.metric (Y I))
  density {I} (hn : I.Nonempty) :
    b.Sounds (∑ i ∈ I, t i) (b.F I) (c.density (c.push Y I))

/-- Linearized density and divergence identities with a single field. -/
structure Rules (s : Space) : Prop where
  lin {p t y Y} (hp : s.Chord p t) (h : s.Sounds t y (c.metric Y))
    (hy : ∀ x ∈ s.S, c.Smooth Y x) :
    s.Sounds t (s.lin p y) (c.density (L c.Λ c.g Y))
  div {p t y Y} (hp : s.Chord p t) (h : s.Sounds t y (c.density Y))
    (hy : ∀ x ∈ s.S, c.Smooth Y x) (x) (hx : x ∈ s.S)
    (hd : Raw.div c.g Y (c.φ x) = 0) : s.div p y x = 0

/-- In the cart frame itself. -/
structure Peel : Prop where
  single {σ : Type} [Finite σ] (Y : Finset σ → MF) (h : Y ∅ = c.g)
    (x) (symm : ∀ I, NearZ x {p | (Y I p).IsSymm}) (hy : ∀ I, HolAt (Y I) x)
    (neg : ((c.g x).det).re < 0) (i) :
    c.push Y {i} x = L c.Λ c.g (Y {i}) x
end Frame

/-! ### Axial descent to the compact transaction equations -/

def drop (a : Patch) (x : K4) : Pnt :=
  ![x 1 - a.ν * x 0, x 2, x 3]

def top (x : Pnt) : K4 := ![0,x 0,x 1,x 2]

namespace Space
variable (s : Space) (a : Patch)

def Printed {A : Type} (y : K4 → A) (z : Pnt → A) : Prop :=
  Set.EqOn y (z ∘ drop a) s.S

def Local {A : Type} [Arcs A] (y : K4 → A) : Prop :=
  ∀ x ∈ s.S, HolAt y x

def Engraved {A : Type} [Arcs A] (y : K4 → A) (z : Pnt → A) : Prop :=
  s.Printed a y z ∧ s.Local y

structure Axial : Prop where
  wide : WideZ s.S
  up (x) (hx : x ∈ a.area) : top x ∈ s.S
  down (x) (hx : x ∈ s.S) : drop a x ∈ a.area
  bg : s.Engraved a s.g a.bg
  negative (x) (hx : x ∈ s.S) : ((s.g x).det).re < 0
  lam : s.Λ = a.Λ

structure Press : Prop where
  lin {p q y y'} (hp : s.Engraved a p q) (hy : s.Engraved a y y') :
    s.Printed a (s.lin p y) (a.lin q y')
  div {p q y y'} (hp : s.Engraved a p q) (hy : s.Engraved a y y') :
    s.Printed a (s.div p y) (a.div q y')
  bend {p q y y'} (hp : s.Engraved a p q) (hy : s.Engraved a y y') (F) :
    s.Printed a (s.bendOn p y F) (a.bendOn q y' F)

end Space

namespace Bar

structure Impression [Finite σ] (b : Bar σ) (a : Patch) : Prop where
  op (I : Finset σ) (p : σ → Freq) (y : Wave)
    (hp : ∀ i, b.Engraved a (b.p i) (p i)) (hy : b.Engraved a (b.y I) y) :
    b.Printed a (b.op I) (a.lin (∑ i ∈ I, p i) y)
  src (I : Finset σ) (p : σ → Freq) (y : Finset σ → Wave)
    (hp : ∀ i, b.Engraved a (b.p i) (p i))
    (hy : ∀ J, J ⊂ I → J.Nonempty → b.Engraved a (b.y J) (y J)) :
    b.Printed a (b.src I) (a.src p y I)

end Bar

/-! ### Quantitative estimates -/

structure Bar.Hot (b : Bar σ) (w : ℝ) : Prop where
  pos : 0 < w
  disc (x) (hx : x ∈ b.S) : ZoomCalc.disc w x ⊆ b.S
  hol (x) (hx : x ∈ b.S) : Hol b.g (ZoomCalc.disc w x)
  price (x) (hx : x ∈ b.S) : Price 0 (b.g x)
  metric (x) (hx : x ∈ b.S) : EE.IsMetric (b.g x)
  det (x) (hx : x ∈ b.S) : Price (w/100) ((b.g x).det + 1)
  lam : Price (-w) b.Λ
  stamped (i x) (hx : x ∈ b.S) : Hol (b.p i) (ZoomCalc.disc w x)
  wave {I} (hi : I.Nonempty) (x) (hx : x ∈ b.S) :
    Hol (b.y I) (ZoomCalc.disc w x) ∧ Hol (b.F I) (ZoomCalc.disc w x)
  depth {I} (hi : I.Nonempty) :
    ∃ r, PriceOn b.S r (b.y I) ∧ PriceOn b.S r (b.F I)
  symm {I} (hi : I.Nonempty) (x) (hx : x ∈ b.S) : (b.F I x).IsSymm
  fields {I} (hi : I.Nonempty) (x) (hx : x ∈ b.S) : (b.y I x).IsSymm

namespace Bar
variable (b : Bar σ)

/-- Momentum normalized by n. -/
def k (n : K) (I : Finset σ) (x : K4) : z :=
  (KC.ofK n)⁻¹ • cvec (b.Hz I x)

/-- Tested hard enough that the omitted equations can be recovered by
the Ward identity. -/
structure HardTest (w : ℝ) (I : Finset σ) : Prop where
  hard (x) (hx : x ∈ b.S) :
    ∃ (q v : z) (n : K), SW.test q v (b.F I x) = 0 ∧ Low (-100*w) n ∧
      Price (-w) v ∧ Price (-w) (b.k n I x) ∧ Low w (b.k n I x ⬝ᵥ v)

/-- Virtual case. -/
structure Virtual (e : ℝ) (n : K) (I : Finset σ) : Prop where
  solves : b.Solves I
  low (x) (hx : x ∈ b.S) : Low e (Tree.sq (b.g x) (b.k n I x))
  slice (x) (hx : x ∈ b.S) : ∃ v, Price (-e) v ∧
    Low e (b.k n I x ⬝ᵥ v) ∧ SW.Slice v (b.y I x)

/-- Secular case with no lab component, probed at a nearby null momentum. -/
structure BalancedAt (w e : ℝ) (n : K) (I : Finset σ) (x : K4) (a : Bench) : Prop where
  setup : a.Setup
  q : Price (-e) a.complexQ
  u : Price (-e) a.complexU
  h : Price (-e) a.h
  inv : Price (10*w) (a.complexU⁻¹ - b.g x)
  scale : ∃ c : KC, Price (-e) c ∧ Low e c ∧
    Price (10*w) (b.k n I x - c • a.complexQ)
  four : a.rest (b.F I x) = 0
  read : a.read (b.y I x) = 0
  slice : SW.Slice axis (b.y I x)

/-- Site prices for a packet: n is the incoming frequency scale and e
a channel loss. f the singleton prices. -/
structure Paid (w e : ℝ) (n : K) (f : σ → ℝ) : Prop where
  fee : 0 < e
  le : 1000000*e < w
  high : Low (-100*w) n
  slope (I x) (hx : x ∈ b.S) : Price (-e) (b.k n I x)
  flare (i x) (hx : x ∈ b.S) : Price (f i) (b.y {i} x)

end Bar

/-- Conservative through-packet loss. -/
abbrev loss (σ : Type) (e : ℝ) := (Nat.card σ + 1 : ℝ) * 10^6 * e

structure Pilot (σ : Type) where
  g : KM
  p : σ → z
  h : σ → KM

namespace Bar

variable (b : Bar σ)

/-- Comparison ingredients common to leading estimates. Model quantities
(`P`) can depend on the observation point. -/
structure Lit (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) : Prop extends b.Paid w e n f where
  gain : 10*loss σ e ≤ d
  cheap : 1000*d ≤ w
  metric (x) (hx : x ∈ b.S) : EE.IsMetric (P x).g
  polar (x) (hx : x ∈ b.S) (i) (hi : i ∈ L) : Tree.Polar (P x).g ((P x).p i) ((P x).h i)
  drift (x) (hx : x ∈ b.S) : Price d (b.g x - (P x).g)
  notes (x) (hx : x ∈ b.S) (i) (hi : i ∈ L) : Price d (b.k n {i} x - (P x).p i)
  lead (x) (hx : x ∈ b.S) (i) (hi : i ∈ L) :
    Price (f i + d) (b.y {i} x - (P x).h i)

/-- Through an incident channel (star observation). -/
structure Incident (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) : Prop extends b.Lit w e n f d L P where
  many : 2 ≤ L.card
  virtual (I) (hi : I ⊆ L) (hn : 2 ≤ I.card) : b.Virtual e n I
  axial (I) (hi : I ⊂ L) (hn : 2 ≤ I.card) (x) (hx : x ∈ b.S) :
    b.y I x *ᵥ axis = 0 ∧ Low e (Tree.mom (P x).p I 0)
  zero (x) (hx : x ∈ b.S) : Tree.mom (P x).p L 0 = 0

variable [DecidableEq σ]

/-- Near-resonant complements arriving about a slower target.
κ is the target frequency; r = κ/n. -/
structure Strike (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) (κ : K4 → K) (o : K4 → z) : Prop extends b.Lit w e n f d L P where
  many : 4 ≤ L.card
  virtual (I) (hi : I ⊆ L) (hn : 2 ≤ I.card) (hm : I.card + 2 ≤ L.card) :
    b.Virtual e n I
  complement (i) (hi : i ∈ L) : b.Solves (L.erase i)
  slice (i) (hi : i ∈ L) (x) (hx : x ∈ b.S) :
    SW.Slice axis (b.y (L.erase i) x)
  conserve (x) (hx : x ∈ b.S) : Tree.mom (P x).p L = 0
  target (x) (hx : x ∈ b.S) : Price (-e) (o x)
  long (i) (hi : i ∈ L) (x) (hx : x ∈ b.S) : Low e ((P x).p i 0)
  sep (i) (hi : i ∈ L) (x) (hx : x ∈ b.S) :
    Low e (Tree.dot (P x).g (o x) ((P x).p i))
  scale : ∃ H, 100*w ≤ H ∧ ∀ x ∈ b.S, ExactPrice (-H) (κ x)
  small (x) (hx : x ∈ b.S) : Price d (κ x / n)
  total (x) (hx : x ∈ b.S) : Price d (b.k (κ x) L x - o x)
  null (i) (hi : i ∈ L) (x) (hx : x ∈ b.S) :
    Price d (KC.ofK (n / κ x) * Tree.sq (b.g x) (b.k n {i} x))

end Bar

def stress [Finite σ] (P : Pilot σ) (L : Finset σ) (o : z) : KM :=
  (- Tree.amp P.g P.p P.h L) • ∑ i ∈ L,
    let v := P.g⁻¹ *ᵥ P.p i
    (2 * Tree.dot P.g o (P.p i))⁻¹ • Matrix.vecMulVec v v

namespace Bar

variable [Finite σ] (b : Bar σ)

/-- Transfer by slower target: pre-correction density (scaled)
is close to the soft stress. Includes after-correction against TT tests
in the source frame, if a complementary solve is performed there at a
constant target frequency. -/
structure Burst (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) (κ : K4 → K) (o : K4 → z) : Prop where
  price (x) (hx : x ∈ b.S) :
    Price ((∑ i ∈ L, f i) - loss σ e) (KC.ofK (κ x/n^3) • b.pre L x)
  leading (x) (hx : x ∈ b.S) :
    Price ((∑ i ∈ L, f i) + d/2)
      (KC.ofK (κ x/n^3) • b.pre L x - stress (P x) L (o x))
  transverse (hi : ∀ I, I ⊂ L → I.Nonempty → b.Solves I) (x) (hx : x ∈ b.S) {H}
    (hk : ExactPrice (-H) (κ x)) :
    Price ((∑ i ∈ L, f i) + H/2)
      (KC.ofK (κ x/n^3) • (b.pre L x *ᵥ b.k (κ x) L x))
  correction {a : K4 → Bench} {k : K} (same : ∀ x, κ x = k)
    (ha : ∀ x ∈ b.S, b.BalancedAt w e k L x (a x))
    (x) (hx : x ∈ b.S) :
    Price ((∑ i ∈ L, f i) + d/2)
      ((a x).test (KC.ofK (k/n^3) • b.op L x))

/-- Estimates given the Ward identities. -/
structure Estimates (w : ℝ) : Prop where
  /-- Recover the full density. -/
  recover {I} (hi : I.Nonempty) (test : b.HardTest w I)
    (h : ∀ J, J ⊂ I → J.Nonempty → b.Solves J) : b.Solves I
  /-- Price, allowing complementary solutions. -/
  price {e n f} (paid : b.Paid w e n f) (I) (hi : I.Nonempty)
    (h : ∀ J, J ⊆ I → 2 ≤ J.card →
      b.Virtual e n J ∨ (∀ x ∈ b.S, ∃ a, b.BalancedAt w e n J x a)) :
    PriceOn b.S ((∑ i ∈ I, f i) - loss σ e) (b.y I)
  /-- Reading the optic. -/
  optic {e n f d L P} (inc : b.Incident w e n f d L P)
    (x) (hx : x ∈ b.S) :
    Price ((∑ i ∈ L, f i) + d/2)
      (b.y L x 0 0 + Tree.optic (P x).g (P x).p (P x).h axis L)
  /-- Reading a slower target. -/
  burst [DecidableEq σ] {e n f d L P κ o} (h : b.Strike w e n f d L P κ o) :
    b.Burst w e n f d L P κ o

end Bar

end

/-! ## Contract -/

class Smith : Prop where
  rules [Zoom] {c : Frame} {s} (fits : c.Fits s) :
    c.Rules s
  peel [Zoom] (c : Frame) : c.Peel
  strike [Zoom] {σ : Type} [Finite σ] {c : Frame} {b : Bar σ} {Y t}
    (h : c.Strikes b Y t) : b.Equations
  press [Zoom] {s : Space} {a} (h : s.Axial a) : s.Press a
  impression [Zoom] {σ : Type} [Finite σ] {b : Bar σ} {a}
    (h : b.Axial a) : b.Impression a
  estimates [Zoom] {σ : Type} [Finite σ] {b : Bar σ}
    (eqs : b.Equations) {w} (hot : b.Hot w) : b.Estimates w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge
