module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs

/-!
# Crossing an optional window: hypothesis package

Used to pay a WKB source by a wave on the slab. The theorem (`cross`)
is in `Cross`.

* Operator P governs smooth propagation, Q the actual equation.
* Either Q=P (as on deep sectors), or we're also given a window,
  with Q compatible with window propagation (as on mild sectors).
* Costs m (frequency), B (budget, in particular for coefficient rates),
  i (source price) are powers exponents. The incidental loss for the
  output wave is a universal constant A times (m+B).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {k : Shape} (s : Scales)

/-- Exact change of the twin PDE at a point, from cylinder to window
(slab) coordinates. The normalization factor needn't be positive. -/
def PresentsBox (Q : Pair k.Idx) (C : Coupler k)
    (B : Box) (y : X 4) (r : ℝ) : Prop :=
  ∀ f : k.Field, CAt 2 f (B.y y) →
    Q.act (f ∘ B.y) y = r • (Twin.of (B.wave k) C.actual).act f (B.y y)

/-- Window bridge. P's principal and host assumptions are separate.
B is a total charge exponent. -/
structure Bridge (P Q : ℋ (Pair k.Idx)) (m B : ℝ) where
  soft : Ev (s.S ≤ s.R ^ 8)
  /-- The underlying optical window. -/
  W : ℋ Window
  scene : Window.Scene W
  scale : scene.K = s.K
  freq : scene.m = m
  charge : scene.c ≤ B
  /-- Through-window angular aperture. -/
  anglesβ : scene.Angles ordinary s.β
  size : Ev (W.radius = s.w)
  /-- Transfer of coupled coefficients. -/
  C : ℋ (Coupler k)
  admits : scene.Admits C
  smooth : Ev (COn ⊤ (C.actual ∘ W.deck.act.y) W.patch)
  /-- Away from shutter, no difference. -/
  clear : Ev (∀ y ∈ s.box, W.deck.w < |y 0| → Q y = P y)
  /-- Characteristic coordinates. -/
  null : Ev (∀ y ∈ s.box, ∀ j, j ≠ 1 → P.a y 0 j = 0)
  /-- In the window we invoke compatibility. -/
  modt (y : ℋ (X 4)) (hy : Ev (y ∈ W.patch)) :
    s.K.Modt ‖Q y‖
  presents (y : ℋ (X 4)) (hy : Ev (y ∈ W.patch)) :
    ∃ r : ℋ ℝ, (∃ b, s.K.Mag b r) ∧ Ev (PresentsBox Q C W.deck.act y r)
  lapse (y : ℋ (X 4)) (hy : Ev (y ∈ W.patch)) :
    s.K.Bd scene.c (W.deck.act.L y 0)⁻¹
  vacuum (y : ℋ (X 4)) (hy : Ev (y ∈ W.patch)) :
    s.K.Negl (W.deck.act.error (W.deck.act.y y))

/-- Hypotheses for `cross`, allowing deep and mild boxes. -/
structure Crossing (P Q : ℋ (Pair k.Idx)) (m B i : ℝ)
    (φ : ℋ (X 4 → ℝ)) (f : ℋ k.Field) : Prop where
  freq : s.K.Mag m s.M
  fast : s.K.Bd B s.S
  host (y : ℋ (X 4)) (hy : Ev (y ∈ s.big)) : Coeffs s P y
  phase (y : ℋ (X 4)) (hy : Ev (y ∈ s.med)) : Phase s P.a φ y
  local_rhs (y : ℋ (X 4)) (hy : Ev (y ∈ s.med)) :
    Local s (s.K.val ^ i) (s.r ^ 108) f y
  early : Ev (∀ y ∈ s.med, y 0 ≤ -0.31 → f y = 0)
  mode : Ev (Q = P) ∨ Nonempty (Bridge s P Q m B) ∧
    Ev (∀ y ∈ s.med, -0.1 ≤ y 0 → f y = 0)

/-- Wave output. -/
structure Crossed (A : ℝ) (Q : ℋ (Pair k.Idx)) (m B i : ℝ)
    (F u : ℋ k.Field) : Prop where
  supp : Ev (∀ y ∈ s.box, u y ≠ 0 → -0.31 < y 0 ∧ ‖X.tail y‖ ≤ s.r ^ 101)
  tame (y : ℋ (X 4)) (hy : Ev (y ∈ s.box)) :
    s.K.Tame y (m+20*B) (i+A*(m+B)) u
  solves (y : ℋ (X 4)) (hy : Ev (y ∈ s.box)) : s.K.Negl (Q.act u y - F y)

def Succeeds (A : ℝ) : Prop :=
  ∀ {k : Shape} (s : Scales) (P Q : ℋ (Pair k.Idx)) (m B i : ℝ) (φ : ℋ (X 4 → ℝ)) (f : ℋ k.Field),
    Crossing s P Q m B i φ f → ∃ u : ℋ k.Field, Crossed s A Q m B i (osc s.M φ f) u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
