module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous

/-!
# Critical action estimate

See ADS, Xray “Summation and the principal part”, and its use for
the working gradient (Y Leak). With a nonlinear change of variables
in place, the gradient is mostly a scalar potential times the wave,
plus a forcing tested on a soft slot. There is a gain for the rest
under a packet dispersion condition. We use a formulation that gives
both a bound for the error and one for its variation.

* `residual`: the error, omitting the main linear terms.
* `price`: size factor depending on amplitude and frequency scale.
* `Critical`: contract for the estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years Action Front

variable [Request] [Design] [Scene]
variable [Potentials] [Press]

/-- Potential term: `x` are the fillers, `y` (input) and `t` (test)
are the open pair. -/
def potentialTerm [UIdx] [Horizon] (F : RawField) (x y t : RunField) : ℂ :=
  cbra (wavePart t) ((potential F x).op (wavePart y))

def softTerm [UIdx] [Horizon] (x y t : RunField) : ℂ :=
  softForm t (wavePart x) (wavePart y)

def residual [Tie] [UIdx] [Horizon] [KitPt] [RawKit] [StagePt]
    (F : RawField) (x t : RunField) : ℂ :=
  gForce F x t + cbra (injectPair t) F - potentialTerm F x x t - softTerm x x t

def price (p l : ℝ) : ℝ := p * l * (1 + p * l) ^ 5

variable [Pace] [Kit] [RakeData]

/-- A rescaled player with a polynomially admissible size. -/
structure Native (i : HPane) (x : Hy RunField) (l : Hy ℝ) : Prop where
  pos : Ev (0 < l)
  poly : l ≐[coarse] 1
  player : Player i (l⁻¹ • x)

section Main

variable [RawKit] [Stage] [Tie]

structure Target [Span] (i : HPane) (F : Hy RawField)
    (x : Hy RunField) (l β : Hy ℝ) : Prop where
  good : GoodForce F
  pos : Ev (0 < l)
  poly : l ≐[coarse] 1
  lower : m ≲[faint] l
  stellar : Stellar i (l⁻¹ • x) β

class Critical : Prop where
  /-- Error estimate. -/
  basic [Span] [GoodSpan] {i : HPane} {F : Hy RawField}
      {x t : Hy RunField} {l β : Hy ℝ}
      (h : Target i F x l β) (ht : Tested i t) :
    ‖residual F x t‖ ≲[faint]
      l * price (P (mark i)) l * (N ^ (-nullGain) + β ^ 2)
  /-- Estimate on the first variation. -/
  variation [Span] [GoodSpan] {i : HPane} {F : Hy RawField}
      {x y t : Hy RunField} {l β : Hy ℝ}
      (h : Target i F x l β) (ht : Tested i t) (hy : Tested i y) (hs : Reflected y) :
    ‖deriv (fun z : ℂ => residual F (x + z • y) t) 0‖ ≲[faint]
      price (P (mark i)) l * (N ^ (-nullGain) + β)
  /-- The tied quadratic correction also has a gain in L². -/
  tie_small [Span] [GoodSpan] {i : HPane} {x : Hy RunField}
      (hx : Tested i x) (hs : Reflected x) :
    Micro.wnorm 1 (tie (injectPair x) (injectPair x)) ≲[faint]
      P (mark i) ^ (1.5 : ℝ) * N ^ (-nullGain)
  differentiable : Ev (∀ [Horizon] (F : RawField) (x y t : RunField),
    Differentiable ℂ (fun z : ℂ => residual F (x + z • y) t))

end Main

/-! ## Multilinearity -/

structure PotentialLaws [UIdx] [Horizon] : Prop where
  linear : IsLinearMap ℂ (fun x => (linearVeil x).op)
  pair_left (y) : IsLinearMap ℂ (fun x => (pairVeil x y).op)
  pair_right (x) : IsLinearMap ℂ (fun y => (pairVeil x y).op)
  force : IsLinearMap ℂ (fun F => (forceVeil F).op)
  soft_left (y t) : IsLinearMap ℂ (fun x => softTerm x y t)
  soft_right (x t) : IsLinearMap ℂ (fun y => softTerm x y t)
  soft_test (x y) : IsLinearMap ℂ (softTerm x y)
  soft_symm (x y t) : softTerm x y t = softTerm y x t

class PotentialAlgebra : Prop where
  laws : Ev (∀ [Horizon], PotentialLaws)

/-! ## Related estimates on the two principal outputs -/

/-- Continuity of potential in parameters. -/
class PotentialWet : Prop where
  cont : Ev (∀ (E : Type) [TopologicalSpace E] (t : E → ℝ) (F : E → RawField) (x : E → RunField),
    Continuous t → Micro.WContinuousOn (temp 1) F Set.univ →
    Micro.WContinuousOn (temp 1) x Set.univ →
    ∀ j k, Continuous (fun z : E × ℝ =>
      ((potentialAt (t z.1) (F z.1) (x z.1)).space z.2).get j k))

/-- A test blind to narrow bandwidths. -/
def LowBlind [Span] (i : HPane) (t : Hy RunField) : Prop :=
  ∀ y : Hy RunField, Leak.Bw N (P (mark i) * N ^ (-0.8 * b)) y →
    coarse.Little ‖cbra t y‖ 1

class PrincipalBounds : Prop where
  potential [Span] [GoodSpan] {i : HPane} {F : Hy RawField} {l : Hy ℝ} {x y t : Hy RunField}
      (hF : GoodForce F) (hx : Native i x l) (hy : Player i y) (ht : Player i t) :
    ‖potentialTerm F x y t‖ ≲[faint]
      P (mark i) * (m + l + P (mark i) * l ^ 2)

  potential_agree [Span] [GoodSpan] {i : HPane} {F : Hy RawField}
      {x x' y y' t : Hy RunField}
      (hF : Motif 8 F) (hx : Acceptable x) (hx' : Acceptable x') (ax : Agree x x' i)
      (hy : Acceptable y) (hy' : Acceptable y') (ay : Agree y y' i)
      (ht : Acceptable t) (nt : RM.Near t i) :
    coarse.Little ‖potentialTerm F x y t - potentialTerm F x' y' t‖ 1
  soft [Span] [GoodSpan] {i : HPane} {x y t : Hy RunField}
      (hx : Player i x) (hy : Player i y) (ht : Player i t) :
    ‖softTerm x y t‖ ≲[faint] P (mark i)
  low_blind [Span] [GoodSpan] {i : HPane} {x y t : Hy RunField}
      (hx : Player i x) (hy : Player i y) (ht : Player i t) (hb : LowBlind i t) :
    coarse.Little ‖softTerm x y t‖ 1
  confined [Span] [GoodSpan] {i : HPane} {x y t : Hy RunField}
      (hx : Player i x) (hy : Player i y) (ht : Player i t)
      (h : Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart x)) :
    coarse.Little ‖softTerm x y t‖ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
