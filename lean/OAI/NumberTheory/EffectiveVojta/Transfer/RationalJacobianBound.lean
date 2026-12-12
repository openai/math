module

public import OAI.NumberTheory.EffectiveVojta.Transfer.RationalJacobian
public import OAI.NumberTheory.EffectiveVojta.Transfer.IntegralGainBound
public import OAI.NumberTheory.EffectiveVojta.Transfer.DenominatorClearing
public import OAI.NumberTheory.EffectiveVojta.Transfer.TruncatedPenalty
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.StandardElements

/-!
# From the integer estimate to the rational logarithmic Jacobian bound

Clear denominators in the integral estimate and apply an auxiliary
expansion to pass from the full penalty to the one-step penalty.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel Rational

universe u

variable {C : Type u}

theorem Rational.of_integral {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] [Finishing M]
    (hb : ∀ {H : M.R} (h : Unlimited H), FullBound h True) :
    RationalLogJacobianBound M := by
  intro H h k E _ _ _ _ φ hk hm I _ _ x hx hi hg b A _ _ y J hJ hn
  have heq : J = _ := funext hJ
  subst J
  obtain ⟨D, hd⟩ := det_directions φ (small h) hk hg hi b
  let y' (a : Option A) := a.elim x y
  let P : Menu h I (Option A) := {
    D := D
    y := fun a i => φ (y' a i)
    j := fun a => φ (b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y' a i)))
    base := none
    jacobian := fun a => (hd (y' a)).symm
    j_ne := fun a => by
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hn a
    generates := fun _ _ => generated φ (small h) hk hg _
    modest := fun _ _ => hm _
  }
  refine truncated (fullBound (hb h)) P _ (fun v => ?_)
  obtain ⟨a, e⟩ := exists_chart (φ ∘ (fun a => b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))))
    (fun a i => φ (y a i)) v
  exact ⟨some a, e.le⟩

/-- The rational logarithmic Jacobian bound, as a model event,
from the effective integer estimate. -/
def rationalLogJacobianBound (hg : Jacobian.IntegerJacobianBound) :
    Event (fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory .rat], RationalLogJacobianBound M) := by
  event_upwards [fullBoundIntegral hg, auxiliaryLaws, exists_st C, exists_intCast_of_limited C]
  intro M hb ha hr hz _ _
  have : Finishing M := { toAuxiliaryLaws := ha, exists_st := hr, integer := hz }
  exact Rational.of_integral (fun h => hb h)

end OAI.NumberTheory.EffectiveVojta.Transfer
