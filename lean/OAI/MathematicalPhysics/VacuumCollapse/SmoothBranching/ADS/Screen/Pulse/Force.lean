module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields

/-!
# Prepayment forcing

See ADS qpre and gend.

We eventually need to solve an actual linear station equation in which
to the variation of compact B one *adds* a known forcing. This forcing f
is provided in `Force`. All statements concern a single setting (they
can later be quantified e.g. over the amplitude dials). Besides Ward
conditions, the main requirement is its localization as the sum of
narrow pulses traveling on two specified radial graphs. In contrast to
the coordinate-change approach, we can use the actual disk coordinates
and the graphs themselves as exact phase references.

The graphs are stored in a `Glass` (after splicing to a fixed common
projective cut). Their requirements, in `Era`, concern just the regular
metric of the reference filling, whereas the compatibility requirements
for f use a different metric: that of the actual screen solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo WGeo Ext
open Echo.Rays (Dir)

section
variable [Request] [Design] [Block]

/-- Radius near the screen. -/
def buffer (w : ℝ) (u : K) : K :=
  massUnit * (3 + u * mon w) / 2

/-- Closed shell for prescribing the force. -/
def shell5 (w : ℝ) : Set (KV 4) := shell (buffer w 5) 1

/-- Cutoff applied before adjustment for screen compatibility.
Argument is radius in body units. -/
def cutValve (w : ℝ) (R : K) : K :=
  K.smoothTransition (2 * ((R - 3) / mon w) - 10.5)

end

variable [Request] [Design] [Block] [Loom]

/-- The two legs for a prepayment packet.

Both start at the same vertex, and at the wall their times differ by π.
`g₀` is the *regular* metric. `ν` is stamp speed. -/
structure Era (P : Plan) (ν : Phase) (g₀ : LabTen) (G : Glass) : Prop where
  start (σ θ n) : G.face σ θ 0 n = G.vertex
  plus (θ n) : G.face .plus θ (K.pi / 2) n = G.cut .plus n
  minus (θ n) : G.face .minus θ (K.pi / 2) n = G.cut .minus n - K.pi
  match_cut : G.cut .plus = G.cut .minus
  price (σ : Dir) (θ x n) (hx : x ∈ Glass.band) :
    Price ((s 600 : ℝ)/2 - c 160) (G.face σ θ x n - σ.val * x)
  even (σ θ x n) (hx : x ∈ Glass.band) :
    G.face σ θ x (-n) = G.face σ θ x n
  cool (σ) : Channel.Cool P σ (c 160) (G.face σ)
  residual (σ θ x n) (hx : x ∈ Glass.band) (hx0 : x ≠ 0) :
    Price (10 * (s 800 : ℝ)) (G.residual ν g₀ σ θ x n)
  exact_near (σ θ x n) (hx : x ∈ Set.Ioo 0 1) :
    G.residual ν g₀ σ θ x n = 0

/-- Leg profiles for the two signs. -/
abbrev Wagon := Dir → Rail (KMat 4 4)

/-- A pair of price-controlled pulses supported in a price-bounded set
of pitch coordinates. -/
structure Cargo (P : Plan) (Q : KMat 3 3) (w T : ℝ) (wag : Wagon) : Prop where
  glyph (σ) : Glyph P Q w σ (wag σ)
  due (σ) : Due (lane w) T (wag σ)
  compact : ∃ M : K, Price 0 M ∧
    ∀ σ q, Price 0 q → M < |q| → ∀ θ x, x ∈ lane w → ∀ n, wag σ q θ x n = 0

open Classical in
/-- Read the profile at disk time t, initial phase θ, angle x and direction n. -/
def arrives {A : Type} [Zero A] (G : Glass) (σ : Dir) (h : Rail A)
    (θ : Phase) (t x : K) (n : KS2) : A :=
  let q := (t - G.face σ θ x n) / pitch
  if Price 0 q then h q θ x n else 0

/-- The pulses sum to give ρ² times the actual field under stamping.
We use representatives in two time windows (for two overlapping radial
intervals), to allow for both pulses near either endpoint. -/
structure Delivers (ν : Phase) (G : Glass) (w : ℝ) (f : LabTen) (wag : Wagon) : Prop where
  center (θ t x) (n : KS2) (hx : x ∈ Set.Icc (bottomAngle w) 1.1) (ht : |t| ≤ wallAngle) :
    rho x ^ 2 • stamp ν f θ (ktx t ((rho x / 2) • n.val)) =
      arrives G .plus (wag .plus) θ t x n +
      arrives G .minus (wag .minus) θ t x n
  wall (θ t x) (n : KS2) (hx : x ∈ Set.Icc 0.5 wallAngle) (ht : t ∈ Set.Icc 0 K.pi) :
    rho x ^ 2 • stamp ν f θ (ktx t ((rho x / 2) • n.val)) =
      arrives G .plus (wag .plus) θ t x n +
      arrives G .minus (wag .minus) (θ + K.pi • ν + Phase.deck) (t - K.pi) x n

/-- Convert covariant forcing to a residual density.
Here used with forcing vanishing through order four at the wall,
so we want zero there. -/
def toRes (g f : LabTen) : LabTen := fun θ x =>
  (2 * EE.Spot.vol (g θ) x / kZ x ^ 4) • EE.raise (g θ x)⁻¹ (f θ x)

/-- Multiply by the screen cutoff. -/
def clipped (w : ℝ) (F : LabTen) : LabTen := fun θ x =>
  cutValve w (2 * krad (space x) / massUnit) • F θ x

/-- A prepayment forcing of price T. -/
structure Force (P : Plan) (Q : KMat 3 3) (w : ℝ)
    (ν : Phase) (g : LabTen) (G : Glass) (T : ℝ) (f : LabTen) : Prop where
  caller : SmoothT f (shell5 w)
  deck : DeckT f (shell5 w)
  invt : InvtT f (shell5 w)
  symm (θ x) (hx : x ∈ shell5 w) : (f θ x).IsSymm
  wall (θ x) (hx : x ∈ shell 1 1) : f θ x = 0
  smooth : SmoothT (toRes g f) (shell5 w)
  div (θ x) (hx : x ∈ shell5 w) : divB ν g (toRes g f) θ x = 0
  phase : phasePair (buffer w 5) g (toRes g f) = 0
  cargo : ∃ wag, Cargo P Q w T wag ∧ Delivers ν G w f wag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
