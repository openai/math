module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.BornWindow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadFan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Medium
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroCoupler

/-!
# Window transmission: estimates and assertions

See `Passage` for the theorems (including construction of a linear solver).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open StableAttractors StableAttractors.Torus

open Axial

/-- Axial signals on a section, grouped in blocks with order on blocks. -/
abbrev Data (k : Shape) := Ax2 k (X 3 → ℂ)

/-- Corresponding space-time signals. -/
abbrev Signals (k : Shape) := Ax2 k Signal

namespace Scene

variable {W : ℋ Window} (s : Scene W) {k : Shape}

/-- Requirements on the coupling. -/
def Admits (C : ℋ (Coupler k)) : Prop :=
  Opt.Pair s.K W.deck W.loss W.cost
    (C.host ∘ W.deck.host.y) (C.actual ∘ W.deck.act.y)

/-- Input data. -/
def Ready (d : ℋ (Data k)) : Prop :=
  ∀ b i, s.Inlet (d b i)

/-- Trace negligible outside the given positions. -/
def Loc (pos : (ℋ (X 3)) → Prop) (d : ℋ (X 3 → ℂ)) : Prop :=
  ∀ x : ℋ (X 3), ¬ s.K.Negl (d x) → pos x

/-- Space-time signal negligible outside the given spatial positions. -/
def Loc4 (pos : (ℋ (X 3)) → Prop) (f : ℋ Signal) : Prop :=
  ∀ x : ℋ (X 4), ¬ s.K.Negl (f x) → pos (X.tail x)

/-- Spectral condition (frequencies in literal units, *not* divided
by a large parameter). -/
def Mic (cone : (ℋ (X 3)) → Prop) (d : ℋ (X 3 → ℂ)) : Prop :=
  ∀ k : ℋ (Z 3), s.K.Spec d k → cone (lat k)

/-- Throughout both buffers. -/
def Buff (cone : (ℋ (X 3)) → Prop) (f : ℋ Signal) : Prop :=
  ∀ u : ℋ ℝ, Ev (u ∈ W.buffers) → s.Mic cone (atU u f)

/-- Stability enough for invariance under encoder and decoder on buffers. -/
def Wide (cone : (ℋ (X 3)) → Prop) : Prop :=
  ∀ x y : ℋ (X 3), cone x → s.K.Bd (s.m - 0.8 * s.δ) (y - x) → cone y

/-- Ratio range. -/
def Ratio {W : ℋ Window} (_s : Scene W) (G : Gauge) (L : ℋ ℝ) (p : ℋ (X 3)) : Prop :=
  G.Dom (X.tail p) (L * W.τ)

/-- Momentum proximity to p. -/
def Near (p q : ℋ (X 3)) : Prop :=
  s.K.Bd (s.m - 0.35 * s.δ) (q - p)

def NearT (p q : ℋ (X 3)) : Prop :=
  s.K.Bd (s.m - 0.35 * s.δ) (q 0 - p 0)

/-- Turn permitted. At high frequency we allow steering if both the
incoming and outgoing momenta are in a near-tangent fan. -/
def Turns (pos : (ℋ (X 3)) → Prop) (p q : ℋ (X 3)) : Prop :=
  s.Near p q ∨
    (1.32 * s.h < s.m ∧ NearFan s.K W.deck s.m s.δ pos p ∧ NearFan s.K W.deck s.m s.δ pos q)

/-- Common bounds on fields (both solution and leading part). -/
structure Bounds (d : ℋ (Data k)) (u : ℋ (Signals k)) : Prop where
  band (b i) : s.strip.Band (u b i)
  inlet (b i) (t : ℋ ℝ) (ht : Ev (t ∈ W.buffers)) :
    s.Inlet (atU t (u b i))
  loc (pos : (ℋ (X 3)) → Prop) (hp : PosStable s.K s.δ pos)
    (h : ∀ b i, s.Loc pos (d b i)) :
    ∀ b i, s.Loc4 pos (u b i)
  long (p : ℋ (X 3))
    (h : ∀ b i, s.Mic (s.NearT p) (d b i)) :
    ∀ b i, s.Buff (s.NearT p) (u b i)
  ratio (G : Gauge) (L : ℋ ℝ) (hl : s.Angles G L)
    (h : ∀ b i, s.Mic (s.Ratio G L) (d b i)) :
    ∀ b i, s.Buff (s.Ratio G L) (u b i)

/-- Norm estimate for fields u and leading part v. The estimates for
linear combinations within each block allow for changing to other
Hilbert norms (frozen changes of basis or weights). Levels `r` can be
chosen later, paying only for switches from lower blocks.
`δ/100000` is a convenient uniform gain exponent. -/
structure Energy (r : k.Pair → ℝ) (d : ℋ (Data k))
    (u v : ℋ (Signals k)) : Prop where
  field (b i) : s.K.L2T (r b) (u b i)
  sharp (t : ℋ ℝ) (ht : Ev (t ∈ W.buffers))
    (b : k.Pair) (z : ℋ (Fin (k.dim b.2) → ℂ)) (hz : s.K.Bd 0 z) :
    s.K.Bd (r b - s.δ / 100000)
      (max 0 (n2t (∑ i, z i • atU t (v b i)) - n2t (∑ i, z i • d b i)))
  spill (t : ℋ ℝ) (ht : Ev (t ∈ W.buffers)) (b i) :
    s.K.L2T (r b - s.δ / 100000) (atU t (u b i - v b i))

/-- Transmission estimates. -/
structure Solved (toll : ℝ) (M : ℋ Medium) (A : ℋ (Wave.LinearEq k.Idx))
    (d : ℋ (Data k)) (u v : ℋ (Signals k)) : Prop where
  /-- Fields are genuinely smooth (eventually). -/
  smooth : Ev (∀ b i, Test (u b i))
  /-- Axial equation holds in the optical patch throughout solution phases. -/
  equation (b i) (x : ℋ (X 4)) (hx : Ev (x ∈ W.patch)) (ht : Ev (x 0 ∈ W.phases)) :
    s.K.Negl ((design k).resid2 M.ops (M.ops.couple A) 0 u b i x)
  /-- Prescribed trace. -/
  trace (b i) : s.K.VanishT (atU W.start (u b i) - d b i)
  lead_trace (b i) : s.K.VanishT (atU W.start (v b i) - d b i)
  /-- Spill only in Born regime. -/
  thick : Ev (¬ W.Born → u = v)
  full : s.Bounds d u
  lead : s.Bounds d v
  /-- Additional microlocal bound on leading part. -/
  turns (pos : (ℋ (X 3)) → Prop) (p : ℋ (X 3))
    (hp : PosStable s.K s.δ pos) (h : ∀ b i, s.Loc pos (d b i))
    (hn : ∀ b i, s.Mic (s.Near p) (d b i)) :
    ∀ b i, s.Buff (s.Turns pos p) (v b i)
  energy (r : k.Pair → ℝ)
    (hr : ∀ b b', b < b' → r b + toll * (s.m + s.c) ≤ r b')
    (hd : ∀ b i, s.K.L2T (r b) (d b i)) :
    s.Energy r d u v

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
