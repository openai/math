module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.BornBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus

/-!
# An optical window

Ordinary data `Window` and assumptions on it, for passing high frequency
waves through an optical shutter.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open StableAttractors StableAttractors.Torus

/-- Data for one window. Solver parameters are computed from these fields. -/
structure Window where
  deck : Deck
  /-- Patch radius. -/
  radius : ℝ
  /-- Longitudinal frequency center. -/
  τ : ℝ
  /-- Section (value of U) on which to prescribe data. -/
  start : ℝ
  /-- Small power allowance as in the box coefficient table. -/
  loss : ℝ
  /-- Larger cost allowance, e.g. for coupling coefficients. -/
  cost : ℝ
  deriving Inhabited

namespace Window

/-- Use the Born solver. -/
def Born (W : Window) : Prop :=
  |W.τ| ≤ W.deck.ℓ ^ (-1.003 : ℝ)

/-- Region (in optical coordinates) where we make the axial interpretation. -/
def patch (W : Window) : Set (X 4) := Metric.ball 0 W.radius

/-- Solution time window. -/
def phases (W : Window) : Set ℝ := {u | |u| ≤ 6 * W.deck.w}

/-- Both buffers (sections allowed). -/
def buffers (W : Window) : Set ℝ :=
  {u | 2 * W.deck.w ≤ |u| ∧ |u| ≤ 5 * W.deck.w}

/-- Scale hypotheses. -/
structure Scene (W : ℋ Window) where
  K : Scale
  /-- Carrier exponent. -/
  m : ℝ
  /-- Shutter exponent. -/
  δ : ℝ
  /-- Waist exponent. -/
  h : ℝ
  /-- Small loss exponent. -/
  σ : ℝ
  /-- Large cost exponent. -/
  c : ℝ
  pos : 0 < δ
  shutter_le : δ ≤ σ
  soft_le : 10000 * σ ≤ m
  waist_ge : 1000000 * σ ≤ h
  cost_ge : 3 * h ≤ c
  table : Opt.Table K W.deck W.loss W.cost
  carrier : K.Mag m W.τ
  shutter : K.Mag (-δ) W.deck.w
  waist : K.Mag (-h) W.deck.ℓ
  loss : K.Mag σ W.loss
  cost : K.Mag c W.cost
  small : Ev (0 < W.radius ∧ 10 * W.radius ≤ 1)
  room : Ev (Metric.ball 0 (8 * W.radius) ⊆ W.deck.dom)
  radius : K.Mag 0 W.radius
  entry : Ev (W.start ∈ W.buffers)

namespace Scene
variable {W : ℋ Window} (s : Scene W)

/-- Space-time spectral strip. -/
def strip : Strip where
  K := s.K
  m := s.m
  d := s.δ / 100
  q := max s.m (s.h + s.σ)
  w := s.m + 3 * s.h
  τ := W.τ
  hτ := s.carrier
  dpos := by linarith [s.pos]
  dle := by linarith [s.pos, s.shutter_le, s.soft_le]
  mq := le_max_left _ _
  qw := by
    apply max_le <;> linarith [s.pos, s.shutter_le, s.soft_le, s.waist_ge]

/-- Allowed input trace. -/
structure Inlet (d : ℋ (X 3 → ℂ)) : Prop where
  reg : s.K.RegT d
  spec : ∀ k : ℋ (Z 3), s.K.Spec d k →
    s.K.Bd (s.m - s.δ / 100) (lat k 0 - W.τ) ∧ s.K.Bd s.m (lat k)

/-- Host bounds governing admissible frequency ratios. If the input ratios
`|η/τ|` are at most L with this gauge, so are the output ratios (on buffers). -/
structure Angles (G : Gauge) (L : ℋ ℝ) : Prop where
  mag : s.K.Mag 0 L
  shift (x : ℋ (X 4)) (hx : Ev (x ∈ W.deck.dom)) (i : Fin 2) :
    G.Dom (W.deck.host.shift i x) L
  v (x : ℋ (X 4)) (hx : Ev (x ∈ W.deck.dom)) :
    G.Dom (W.deck.host.v x) (L ^ 2)
  lapse (x : ℋ (X 4)) (hx : Ev (x ∈ W.deck.dom)) :
    G.Dom (W.deck.host.lapse x) 1
  lapse_inv (x : ℋ (X 4)) (hx : Ev (x ∈ W.deck.dom)) :
    G.Dom (W.deck.host.lapse x)⁻¹ 1
  gamma (x : ℋ (X 4)) (hx : Ev (x ∈ W.deck.dom)) (i j : Fin 2) :
    G.Dom (W.deck.host.gamma i j x) 1
  ell : Opt.Elliptic G W.deck.host

end Window.Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
