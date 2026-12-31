module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
public import OAI.Analysis.AsymptoticField.Magnitude


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set
variable [Scale]

open scoped Matrix Matrix.Norms.Elementwise

/-- Programming one segment. -/
structure Seg where
  radius : 𝓡
  n : Hyper ℕ
  m : Hyper ℕ → 𝓡
  f : Hyper ℕ → Hyper ℕ → AsymptoticVector3 → AsymptoticVector3
  back : Hyper ℕ → Hyper ℕ → AsymptoticVector3 → AsymptoticVector3
  /-- Plane mapping (backward) in disk coordinates. -/
  p : Hyper ℕ → Hyper ℕ → Bool → AsymptoticVector2 → AsymptoticVector2
  /-- Vertical advance multiplier. -/
  q : Hyper ℕ → Hyper ℕ → Bool → AsymptoticVector2 → 𝓡
  travel : Hyper ℕ → AsymptoticSynthesis.Travel
  /-- Work radius for the motion; not necessarily the guide radius. -/
  work : 𝓡
  weight : Hyper ℕ → 𝓡

namespace Seg

def guide (g : Seg) (i : Hyper ℕ) : Bool → AsymptoticVector2 → AsymptoticVector3 :=
  atGuide (g.radius * g.m i)

/-- Nominal maps through one range. -/
structure Maps (g : Seg) (i j : Hyper ℕ) : Prop where
  reg : Regular (g.f i j)
  regular_back : Regular (g.back i j)
  left : Function.LeftInverse (g.back i j) (g.f i j)
  right : Function.RightInverse (g.back i j) (g.f i j)
  equiv : ∀ (k : O2) x, g.f i j (k.act x) = k.act (g.f i j x)
  det : ∀ x, (jacobianWithin univ (g.f i j) x).det = 1
  guide : ∀ b x, x ⬝ᵥ x ≤ 1 → g.f i j (g.guide i b (g.p i j b x)) = g.guide j b x
  plane : ∀ b x, g.f i j x 2 = guideZ b ↔ x 2 = guideZ b
  normal : ∀ b x, x ⬝ᵥ x ≤ 1 →
    jacobianWithin univ (g.f i j) (g.guide i b (g.p i j b x)) 2 2 = g.q i j b x
  p_bij : ∀ b, Function.Bijective (g.p i j b)
  p_eq : ∀ b x, 0.01 ≤ x ⬝ᵥ x → g.p i j b x = x
  p_equiv : ∀ b (k : O2) x, g.p i j b (k.act2 x) = k.act2 (g.p i j b x)
  q_equiv : ∀ b (k : O2) x, g.q i j b (k.act2 x) = g.q i j b x
  p_regular : ∀ b, Regular (g.p i j b)
  q_regular : ∀ b, Regular (g.q i j b)
  p_jet : ∀ b x, JetBound {v | ‖v‖ ≤ 1} (fun y => g.p i j b y - y) x 1
  q_jet : ∀ b x, JetBound {v | ‖v‖ ≤ 1} (g.q i j b) x (‖g.m i / g.m j‖ ^ 2)
  m_le : ‖g.m j‖ ≤ ‖g.m i‖

/-- Additional costs required for individual steps. -/
structure Step (g : Seg) (i : Hyper ℕ) : Prop where
  request : AsymptoticSynthesis.Request 0 g.work (g.travel i)
  endpoint : (g.travel i).f 1 = g.f i (i + 1)
  jet_f : ∀ x, JetBound {v | ‖v‖ ≤ 1} (fun y => g.f i (i + 1) y - y) x 1
  jet_back : ∀ x, JetBound {v | ‖v‖ ≤ 1} (fun y => g.back i (i + 1) y - y) x 1
  cost_f : ∀ x, cmag (jacobianWithin univ (g.f i (i + 1)) x) ≤ g.weight (i + 1) / g.weight i / 100
  cost_back : ∀ x, cmag (jacobianWithin univ (g.back i (i + 1)) x) ≤
    g.weight (i + 1) / g.weight i / 100
  m_eq : ‖g.m (i + 1)‖ = ‖g.m i‖

variable [Params]

/-- Requirements independent of which feed will be used. -/
structure Good (g : Seg) : Prop where
  radius_one : 1 ≤ g.radius
  radius_arch : g.radius ≼ₐ 1
  length : 0 < g.n
  small : g.n.Small
  start : g.m 0 = 1
  m_pos : ∀ ⦃i⦄, i ≤ g.n → 0 < g.m i
  m_ge : ∀ ⦃i⦄, i ≤ g.n → de (-60) ≤ ‖g.m i‖
  weight_zero : g.weight 0 = 1
  weight_geo : ∀ ⦃i j⦄, i < j → j ≤ g.n → 100 * g.weight i ≤ g.weight j
  weight_max : ∀ ⦃i⦄, i ≤ g.n → ‖g.weight i‖ ≤ de 10000
  work_one : 1 ≤ g.work
  work_max : ‖g.work‖ ≤ 1
  maps : ∀ ⦃i j⦄, i ≤ j → j ≤ g.n → g.Maps i j
  step : ∀ ⦃i⦄, i < g.n → g.Step i
  f_refl : ∀ ⦃i⦄, i ≤ g.n → g.f i i = id
  p_refl : ∀ ⦃i⦄, i ≤ g.n → ∀ b, g.p i i b = id
  q_refl : ∀ ⦃i⦄, i ≤ g.n → ∀ b x, g.q i i b x = 1
  p_trans : ∀ ⦃i j k⦄, i ≤ j → j ≤ k → k ≤ g.n →
    ∀ b x, g.p i k b x = g.p i j b (g.p j k b x)
  q_trans : ∀ ⦃i j k⦄, i ≤ j → j ≤ k → k ≤ g.n →
    ∀ b x, g.q i k b x = g.q j k b x * g.q i j b (g.p j k b x)
  ni_m : NearlyInternal g.m
  ni_weight : NearlyInternal g.weight
  ni_f : NearlyInternal fun t : Hyper ℕ × Hyper ℕ × AsymptoticVector3 => g.f t.1 t.2.1 t.2.2
  ni_back : NearlyInternal fun t : Hyper ℕ × Hyper ℕ × AsymptoticVector3 => g.back t.1 t.2.1 t.2.2
  ni_p : ∀ b, NearlyInternal fun t : Hyper ℕ × Hyper ℕ × AsymptoticVector2 => g.p t.1 t.2.1 b t.2.2
  ni_q : ∀ b, NearlyInternal fun t : Hyper ℕ × Hyper ℕ × AsymptoticVector2 => g.q t.1 t.2.1 b t.2.2
  ni_v : NearlyInternal fun t : Hyper ℕ × 𝓡 × AsymptoticVector3 => (g.travel t.1).v t.2.1 t.2.2

structure Horizontal (g : Seg) : Prop extends g.Good where
  m_one : ∀ ⦃i⦄, i ≤ g.n → g.m i = 1

structure Vertical (g : Seg) : Prop extends g.Good where
  p_id : ∀ ⦃i j⦄, i ≤ j → j ≤ g.n → ∀ b, g.p i j b = id
  q_ratio : ∀ ⦃i j⦄, i ≤ j → j ≤ g.n → ∀ b x, g.q i j b x = (g.m i / g.m j) ^ 2

/-- Transport through one segment (the actual marks & boxes). -/
structure Carries (g : Seg) (s : Hyper ℕ → Shape) : Prop where
  radius : ∀ ⦃i⦄, i ≤ g.n → (s i).radius = g.radius
  m : ∀ ⦃i⦄, i ≤ g.n → (s i).m = g.m i
  good : ∀ ⦃i⦄, i ≤ g.n → (s i).Good
  transfer : ∀ ⦃i j⦄, i ≤ j → j ≤ g.n → (s i).Transfer (s j) (g.back i j)
  back_trans : ∀ ⦃i j k⦄, i ≤ j → j ≤ k → k ≤ g.n → ∀ ⦃x⦄, (s k).mark x →
    g.back i k x = g.back i j (g.back j k x)

end Seg

/-! ## Result of the stretches -/

section
variable [Params]

/-- The terminal radius profile. Relative derivatives ordinary in the
sharp norm. -/
structure Width (ell : 𝓡 → 𝓡) : Prop where
  pos : ∀ z, 0 < ell z
  le_one : ∀ z, ell z ≤ 1
  lower : ∀ z, de (-60) ≤ ‖ell z‖
  tiny : ∀ ⦃z⦄, 0.8 ≤ |z| → ‖ell z‖ = de (-60)
  reg : Regular ell
  jet : ∀ z, JetBound {v | ‖v‖ ≤ 1} ell z ‖ell z‖

/-- Bulk slope criterion in one cell. -/
structure Tilt (s : Shape) (b : AsymptoticVector3 → AsymptoticVector2)
    (x : AsymptoticVector3) : Prop where
  safe : ¬s.cap x
  tangent : ∀ ⦃v⦄, ‖v‖ < 1 →
    (s.patch x).n v ⬝ᵥ Sinv x (mk3 (b (pos x v)) 1) = 0
  co : s.Co x b ‖L x‖

structure Buffered (s : Shape) (ell : 𝓡 → 𝓡) (b : AsymptoticVector3 → AsymptoticVector2)
    (cut : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular b
  le : ∀ x, ‖b x‖ ≤ ‖ell (x 2)‖
  diff : ∀ x w, ‖dirDerivWithin univ w b x‖ ≤ ‖w‖
  equiv : ∀ (g : O2) x, b (g.act x) = g.act2 (b x)
  regular_cut : Regular cut
  jet_cut : ∀ x, JetBound {v | ‖hor v‖ ≤ ‖ell (x 2)‖ ∧ ‖v 2‖ ≤ 1} cut x 1
  equiv_cut : ∀ (g : O2) x, cut (g.act x) = cut x
  covers : ∀ ⦃x⦄, s.mark x → |x 2| ≤ 0.9 → cut x = 1
  box : ∀ ⦃x⦄, cut x ≠ 0 → Spot x ∧ ‖L x‖ = ‖ell (x 2)‖ ∧ ‖K x‖ = 1
  tilt : ∀ ⦃x⦄, cut x ≠ 0 → Tilt s b x

/-- Terminal node bounds. -/
structure Nozzle (s : Shape) (ell : 𝓡 → 𝓡) : Prop where
  size : ∀ ⦃x⦄, s.mark x → ‖L x‖ = ‖ell (x 2)‖
  gap : ∀ ⦃x⦄, s.mark x → ‖K x‖ = 1
  slope : ∃ b cut, Buffered s ell b cut

/-- Programming both stretches. -/
structure Geometry where
  h : Seg
  v : Seg
  ell : 𝓡 → 𝓡

structure Geometry.Carries (g : Geometry) (s : Shape) (h v : Hyper ℕ → Shape) :
    Prop where
  horizontal : g.h.Carries h
  vertical : g.v.Carries v
  entry : h 0 = s
  junction : h g.h.n = v 0
  exit : Nozzle (v g.v.n) g.ell

structure Geometry.Good (g : Geometry) (T : Turn) : Prop where
  radius_h : g.h.radius = T.radius
  radius_v : g.v.radius = T.radius
  horizontal : g.h.Horizontal
  vertical : g.v.Vertical
  width : Width g.ell
  adaptable : ∀ (f : Feed), f.Good T → ∃ h v, g.Carries f.entry h v

end

/-!
## Choices of geometry for the tip stretches

A Turn is specified, and we choose the nominal motions
for both segments. These choices suffice for programming their steps.

The actual tilt from folding (`FeedPlan`) will be chosen much later.
Then we fix the nominal shapes carrying it all the way through both
segments.
-/

class TurnPlan where
  turn : Turn

class Layout where
  geo : Geometry

class FeedPlan where
  feed : Feed

/-- Nominal shapes, propagated from the chosen feed. -/
class Pattern where
  h : Hyper ℕ → Shape
  v : Hyper ℕ → Shape

abbrev entrance [FeedPlan] := FeedPlan.feed.entry
abbrev exit [Layout] [Pattern] := Pattern.v Layout.geo.v.n

variable [Params]

class TurnOK [TurnPlan] : Prop where
  good : TurnPlan.turn.Good

class LayoutOK [TurnPlan] [Layout] : Prop where
  good : Layout.geo.Good TurnPlan.turn

class FeedOK [TurnPlan] [FeedPlan] : Prop where
  good : FeedPlan.feed.Good TurnPlan.turn

class PatternOK [Layout] [FeedPlan] [Pattern] : Prop where
  carries : Layout.geo.Carries entrance Pattern.h Pattern.v

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
