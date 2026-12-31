module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISize

/-!
# Pointwise kernel claims for ray estimates

Cf. ADS Xray, "The one-ray and two-ray estimates". A point and direction
along the ray (and a few auxiliary quantities) are summarized in `Tip`.
We use covectors on the double cone with unit spatial part.
The claims below combine the estimates one might make over
all dyadic cap widths into a single kernel majorant.

* `currentK`, `tieK`: current and response kernels, respectively.
* `comboK`: combination with cancellation, as expressed by a primitive up a ray.
* `pairedK`: pairing a current with a response; again we specify a primitive.
  We can differentiate along **either** ray, to put the derivative
  on the slower weight. We do not need a primitive for an expression
  pairing two responses; see the analytic estimates.

The output is evaluated at a point `x` in physical space. We also give
difference estimates with the empty background. These apply when
the source point and covector are common.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glaze

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

structure Tip where
  y : ESU
  e : Mat 4 4
  π : V 4
  n : V 4

/-- Valid on the cone at solder `σ`. -/
def On (σ : ESU → Mat 4 4) (w : Tip) : Prop :=
  w.e = σ w.y ∧
  ∃ s u, rad u = 1 ∧
    let g := w.eᵀ * ESU.eta * w.e
    w.π = rootCov g s u ∧ w.n = rootRay g s u

def Advances (w : ℝ → Tip) (t : ℝ) : Prop :=
  HasDerivAt (fun τ => (w τ).y.1) 1 t ∧
  HasDerivAt (fun τ => (w τ).y.2.1)
    (mulQ (packQ (space (w t).n) 0) (w t).y.2.1) t ∧
  DifferentiableAt ℝ (fun τ => ((w τ).e, (w τ).π)) t

/-- Derivative cost data. -/
def rate (w : ℝ → Tip) (t : ℝ) :=
  deriv (fun τ => ((w τ).e, (w τ).π)) t

def embed (x : ESU) (w : Tip) :=
  ((x.1, x.2.1), (w.y.1, w.y.2.1), w.e, w.π)

/-- Smoothness, using ambient coordinates; the tangent does not enter. -/
def Nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ESU → Tip → E) (x : ESU) (w : Tip) : Prop :=
  ∃ g, ContDiffAt ℝ ∞ g (embed x w) ∧ ∀ x w, f x w = g (embed x w)

/-- Extra spectral cutoff in `pairedK`. -/
def testable (k : ℝ) (o : Option ℝ) : Prop :=
  ∀ l ∈ o, 1 ≤ l ∧ k / 2 ^ 10 ≤ l ∧ l ≤ k * 2 ^ 10

variable [Request] [Design]

section
variable [Moment]

def source (s : Tile) (w : Tip) : Prop :=
  s.chart.valid w.y ∧ ‖s.chart.focus w.y‖ ≤ 0.1

def distK (k : ℝ) (x : ESU) (w : Tip) :=
  k⁻¹ + cdist x w.y

open Classical in
def thin (s : Tile) (x : ESU) (w : Tip) :=
  if s.chart.valid x ∧ ‖s.chart.focus x‖ ≤ 0.24 then
    let Y := s.chart.focus w.y
    |(s.chart.focus x - Y) ⬝ᵥ (s.chart.cot Y *ᵥ w.π)|
  else (0 : ℝ)

/-- The majorant. -/
def hood (j : ℕ) (s : Tile) (k : ℝ) (x : ESU) (w : Tip) :=
  let d := distK k x w
  1 / (d ^ 3 * (1 + k * s.aperture k * d + k * thin s x w) ^ j)

variable [RawKit] [TieSym]

def currentK (k : ℝ) (x : ESU) (w : Tip) :=
  toFn (rayCurrent k w.y w.e w.n) x

def tieK (s : Tile) (k : ℝ) (x : ESU) (w : Tip) :=
  toFn (rayTie s k w.e w.y w.π) x

def comboK (K : COp Ix.State Ix.State) (s : Tile) (k : ℝ) (x : ESU) (w : Tip) :=
  toFn (rayCombo K s k w.y w.e w.π w.n) x

def pairedK (o : Option ℝ) (s : Tile) (k : ℝ) (v w : Tip) : ℂ :=
  let T := rayTie s k w.e w.y w.π
  jLow v.e v.n ⬝ᵥ toFn (projectConn (o.elim T (fun l => cut l T))) v.y

/-- One-ray bounds in a background. -/
structure Single (j : ℕ) (C : ℝ) (s : Tile) (k : ℝ)
    (σ : ESU → Mat 4 4) (K : COp Ix.State Ix.State)
    (g : ESU → Tip → Ix.State → ℂ) : Prop where
  bound (x : ESU) {w : Tip} (h : On σ w) (hs : source s w) :
    ‖currentK k x w‖ ≤ C * hood j s k x w ∧
    ‖tieK s k x w‖ ≤ C * hood j s k x w ∧
    ‖comboK K s k x w‖ ≤ C * hood j s k x w ∧
    ‖g x w‖ ≤ C * hood j s k x w / k
  nice (x : ESU) {w : Tip} (h : On σ w) (hs : source s w) : Nice g x w
  along (x : ESU) {w : ℝ → Tip} {t : ℝ} (ha : Advances w t)
      (h : On σ (w t)) (hs : source s (w t)) :
    DifferentiableAt ℝ (fun τ => g x (w τ)) t ∧
    ‖comboK K s k x (w t) - deriv (fun τ => g x (w τ)) t‖ ≤
      C * hood j s k x (w t) * (distK k x (w t) / s.R) * (1 + ‖rate w t‖)

/-- Majorant for the errors in the paired case. -/
def shadow (j : ℕ) (s : Tile) (k : ℝ) (v w : Tip) :=
  hood j s k v.y w * (‖v.n - w.n‖ + distK k v.y w / s.R)

structure PairedReply (j : ℕ) (C : ℝ) (s : Tile) (k : ℝ)
    (σ : ESU → Mat 4 4) (o : Option ℝ) (f : ESU → Tip → ℂ) : Prop where
  bound {v w : Tip} (hv : On σ v) (hw : On σ w) (hs : source s w) :
    ‖pairedK o s k v w‖ ≤ C * hood j s k v.y w / k ∧
    ‖f v.y w‖ ≤ C * hood j s k v.y w / k ^ 2
  nice (x : ESU) {w : Tip} (h : On σ w) (hs : source s w) : Nice f x w
  first {w : Tip} {v : ℝ → Tip} {t : ℝ} (ha : Advances v t)
      (hv : On σ (v t)) (hw : On σ w) (hs : source s w) :
    DifferentiableAt ℝ (fun τ => f (v τ).y w) t ∧
    ‖pairedK o s k (v t) w + deriv (fun τ => f (v τ).y w) t‖ ≤ C * shadow j s k (v t) w / k
  second {v : Tip} {w : ℝ → Tip} {t : ℝ} (ha : Advances w t)
      (hv : On σ v) (hw : On σ (w t)) (hs : source s (w t)) :
    DifferentiableAt ℝ (fun τ => f v.y (w τ)) t ∧
    ‖pairedK o s k v (w t) - deriv (fun τ => f v.y (w τ)) t‖ ≤
      C * shadow j s k v (w t) / k * (1 + ‖rate w t‖)

variable [StagePt] [KitPt]

def CommonTip (v w : Tip) : Prop :=
  On (bothSolder pump) v ∧ On (fun _ => 1) w ∧ v.y = w.y ∧ v.π = w.π

structure SingleDiff (j : ℕ) (C : ℝ) (s : Tile) (k : ℝ)
    (g : ESU → Tip → Ix.State → ℂ) : Prop where
  bound (x : ESU) {v w : Tip} (h : CommonTip v w) (hs : source s v) :
    ‖currentK k x v - currentK k x w‖ ≤ C * hood j s k x v * kitSize ∧
    ‖tieK s k x v - tieK s k x w‖ ≤ C * hood j s k x v * kitSize ∧
    ‖comboK opK s k x v - comboK opEmpty s k x w‖ ≤ C * hood j s k x v * kitSize ∧
    ‖g x v - g x w‖ ≤ C * hood j s k x v / k * kitSize
  along (x : ESU) {v w : ℝ → Tip} {t : ℝ} (hav : Advances v t) (haw : Advances w t)
      (h : CommonTip (v t) (w t)) (hs : source s (v t)) :
    ‖(comboK opK s k x (v t) - deriv (fun τ => g x (v τ)) t) -
      (comboK opEmpty s k x (w t) - deriv (fun τ => g x (w τ)) t)‖ ≤
      C * hood j s k x (v t) * (distK k x (v t) / s.R) *
      (kitSize * (1 + ‖rate v t‖ + ‖rate w t‖) + ‖rate v t - rate w t‖)

end

class GlazeAPI [Scene] [Stage] [Kit] [RawKit] [TieSym] : Prop where
  uniform (j : ℕ) :
    ∃ C : Hy ℝ, Ev (0 < C) ∧ (C ≲[Budget.subpow 0 M⁻¹] 1) ∧
    Ev (∀ (s : Tile) (k : ℝ), k ∈ dyads → s.Shape k →
      (∃ g, Single j C s k (bothSolder pump) opK g ∧
        Single j C s k (fun _ => 1) opEmpty g ∧
        SingleDiff j C s k g) ∧
      (∀ o, testable k o → ∃ f, PairedReply j C s k (bothSolder pump) o f))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glaze
