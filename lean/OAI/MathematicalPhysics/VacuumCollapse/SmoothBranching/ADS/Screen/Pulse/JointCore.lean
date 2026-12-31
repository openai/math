module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Filter

/-!
# High pulse packets

For the high step in ADS qpre.

A parcel is a field written as sum of four pieces:
* two long legs following the reference cones away from both endpoints,
* two short pieces near the wall crossing and vertex event.

Each piece has its own clock. Handles are kept on both ends: decompositions are
not unique where short pieces meet long ones. This overlap lets us take advantage
of the slack in estimates by **enlarging the overlap** at each step, by arbitrarily
small positive increments in the buffer exponent. We need neither uniqueness of
splitting nor Laurent data for this joint. At the neck between short and body
scales we do retain Laurent data (`Neck.Both`).

Below, radial variable x is an angle. At the wall, use s = N · depth; at the
center, s = N · rho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo WGeo
open Echo.Rays (Dir)
open scoped Matrix

/-! ## Scales -/

/-- A narrow band and choice of buffers for it.
* `l`, `h`: lowest (if `lower`) and highest temporal frequency exponents.
* `r`: reference frequency exponent, at least `h`, used to scale coordinates.
* `β`: size exponent for overlap with short regions.
* `j`: cost for the short neck range.
-/
structure BandSpec where
  l : ℝ
  h : ℝ
  j : ℝ
  β : ℝ
  r : ℝ
  lower : Bool

/-- Which short region. -/
inductive Dock where
  | center
  | wall
  deriving DecidableEq

variable {A : Type}

namespace BandSpec
variable (T : BandSpec)

/-- Relaxation to T'. -/
structure Loosen (T' : BandSpec) : Prop where
  freq : T.r ≤ T'.r
  width : T.h ≤ T'.h
  neck : T.j ≤ T'.j
  buffer : T.β - T.r ≤ T'.β - T'.r
  gap : T'.lower → T.lower ∧ T'.l ≤ T.l

section
variable [Zoom]

def N : K := mon (-T.r)
def B : K := mon (-T.β)
def b : K := mon T.j

/-- Short radial variable. -/
def short : Dock → K → K
  | .center, x => T.N * rho x
  | .wall, x => T.N * depth x

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Band and support in scaled time. -/
structure string (f : K → A) : Prop where
  band : TimeBand T.lower (T.l - T.r) (T.h - T.r) f
  support (q) : f q ≠ 0 → Price (-T.β) q

end
end BandSpec

section
variable [Zoom]

/-- Time about which to roll a short field. -/
def Dock.home : Dock → K
  | .center => 0
  | .wall => wallAngle

/-- Short field: scaled time offset q, scaled radius s, direction n. -/
abbrev Slip (A : Type) := K → K → KS2 → A

def Slip.eval (f : Slip A) (z : K × K × KS2) : A :=
  f z.1 z.2.1 z.2.2

/-- Center short radial widths: unit, intersected with a relative width. -/
def shortBall (p : ℝ) (s : K) : Set K :=
  kBall 0 s ∩ relBall p s

end

variable [Request] [Design] [Block]

/-- Allowed bands for parcels. -/
structure BandSpec.OK (T : BandSpec) : Prop where
  narrow : T.r - 20 ≤ T.l
  span : T.l ≤ T.h
  freq : T.h ≤ T.r
  high : s 460 ≤ T.r
  top : T.h ≤ pitchExp
  buffer : T.β ∈ Set.Icc (s 445 : ℝ) (s 446)
  neck : T.j ∈ Set.Icc 12 15

namespace BandSpec
variable (T : BandSpec)

/-- Ratio used for the short Neck. -/
def gap : K := burner * massUnit * T.N / T.b

def shortY (s : K) : K := burner * massUnit * T.N / s

def floor : K := 3 * massUnit * T.N

/-- Short radial domains. -/
def reach (w : ℝ) : Dock → Set K
  | .center => {s | T.floor ≤ s ∨ s ∈ relBall w T.floor}
  | .wall => {s | 0 ≤ s ∨ High 0 s}

end BandSpec

variable [Loom]

/-! ## Components of a parcel -/

def Stage.event (S : Stage) : Dock → KS2 → K
  | .center, _ => S.G.vertex
  | .wall, n => S.G.cut .plus n

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable (S : Stage) (T : BandSpec)

/-- Long-leg fields, through the full angle interval.
Time coordinate q = N · (t - face). -/
structure Stave (σ : Dir) (f : Rail A) : Prop where
  lifts_coord (i : Cart.Index A) :
    LiftsOn (fun z => Cart.coord (f.eval z) i) (Set.univ ×ˢ Channel.belt (track T.r))
  bound : ∃ p, ∀ (q θ x) (_ : x ∈ track T.r) (n), Price p (f q θ x n)
  cool (q) : Channel.Cool S.P σ T.r (f q)
  string (θ x) (hx : x ∈ track T.r) (n) : T.string (fun q => f q θ x n)

/-- Long leg supported away from endpoints. -/
structure Long (σ : Dir) (f : Rail A) : Prop extends Stave S T σ f where
  support (q θ x) (hx : x ∈ track T.r) (n) :
    f q θ x n ≠ 0 → ∀ d, 1 ≤ T.short d x

/-- Short field. Time coordinate q = N · (t - event). -/
structure Close (d : Dock) (f : Slip A) : Prop where
  lifts_coord (i : Cart.Index A) :
    LiftsOn (fun z => Cart.coord (f.eval z) i) (Set.univ ×ˢ T.reach S.w d ×ˢ Set.univ)
  bound : ∃ p, ∀ (q s) (_ : s ∈ T.reach S.w d) (n), Price p (f q s n)
  string (s) (hs : s ∈ T.reach S.w d) (n) : T.string (fun q => f q s n)
  support (q s) (hs : s ∈ T.reach S.w d) (n) : f q s n ≠ 0 → Price (-T.β) s
  wall (hd : d = .wall) (q s) (hs : s ∈ T.reach S.w d) (n) :
    Hol (Function.uncurry (f q)) (kBall 0 s ×ˢ kBall S.P.p n)
  center (hd : d = .center) (q s) (hs : s ∈ T.reach S.w d) (n) :
    Hol (fun z => f q z.1 (yaw S.Q z.2.1 z.2.2))
      (shortBall S.w s ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n)
  far (hd : d = .center) (q s) (hs : s ∈ T.reach S.w d)
      (hy : High 0 (T.shortY s)) (n) :
    Hol (Function.uncurry (f q)) (shortBall S.P.p s ×ˢ kBall S.P.p n)
  both (hd : d = .center) (q n) :
    Neck.Both T.gap (fun X => f q (T.b * X) n)

end

/-! ## Actual field -/

/-- Choose a turn. Used for fields vanishing near ties. -/
def clockTurn (t : K) : K :=
  Classical.epsilon (fun j => IntK j ∧ |t - K.pi * j| ≤ K.pi/2)

/-- Roll a local expression into lab coordinates. The expression
uses stamp phase and polar coordinates. -/
def reel (ν : Phase) (origin : K → K) (expr : Phase → K → K → KS2 → A) : TField A :=
  unstamp ν (fun θ p =>
    let x := angleAt p
    let j := clockTurn (p 0 - origin x)
    expr (θ + j • (K.pi • ν + Phase.deck)) (p 0 - K.pi * j) x (dirAt p))

variable (S : Stage) (T : BandSpec)

/-- Long contribution in lab coordinates. -/
def lay (σ : Dir) (f : Rail A) : TField A :=
  reel S.ν (fun x => σ.val * x) (fun θ t x n =>
    f (T.N * (t - S.G.face σ θ x n)) θ x n)

/-- Short contribution in lab coordinates. -/
def pit (d : Dock) (f : Slip A) : TField A :=
  reel S.ν (fun _ => d.home) (fun _ t x n =>
    f (T.N * (t - S.event d n)) (T.short d x) n)

def dispatch [Add A] (u : Dir → Rail A) (v : Dock → Slip A) : TField A :=
  lay S T .plus (u .plus) + lay S T .minus (u .minus) +
    pit S T .center (v .center) + pit S T .wall (v .wall)

/-- Invoke a time operator on stamp lines. -/
def passTime (ν : Phase) (op : (K → A) → (K → A)) : TField A → TField A :=
  stamped ν (fun f p => op (fun t => f (ktx t (space p))) (p 0))

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def passLP (ν : Phase) (e : ℝ) : TField A → TField A :=
  passTime ν (LP e)

/-- A high packet field. Only its values through the shell with halos
(`sea`) matter. There is no requirement on how the decomposition
between long and short is chosen, nor on the price of any part
relative to the whole. -/
def Parcel (S : Stage) (T : BandSpec) (f : TField A) : Prop :=
  ∃ (u : Dir → Rail A) (v : Dock → Slip A),
    (∀ σ, Long S T σ (u σ)) ∧ (∀ d, Close S T d (v d)) ∧
      ∀ θ, Set.EqOn (f θ) (dispatch S T u v θ) (sea S.w T.r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
