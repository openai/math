module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Handoff
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LowMain
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.InteractionMain
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarCost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.BulkPrices
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Closing all the far estimates

The input here includes improved control on the compact overlap.
First we obtain the lower-order estimates (`Pair.low`) to feed into bulk
pricing. On the primed side we apply the same theorem to a diagonal pair,
at a higher order. Then the interaction/energy estimate improves all the
integral costs. Repeating the lower-order estimate improves the peak;
note this last step needs *only* boundedness of the peak.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {s : Law P W A} {w w' : Wave d P W A}
  {N : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}

private theorem wave_self : w - w = 0 :=
  Wave.ext (sub_self w.p) (sub_self w.q) (sub_self w.u) (sub_self w.a)

private theorem zero_param : (0 : Wave d P W A).Param ε θ t where
  p _ _ _ := Jet.Cap.zero
  q _ := Major.of_forall fun _ _ _ _ => Jet.Cap.zero

namespace Law

private theorem zero_costs : s.Costs 0 N ε θ t where
  u _ := FarCost.zero
  v _ := by rw [v_zero]; exact FarCost.zero
  a _ := FarCost.zero
  deep _ := by rw [deep_zero]; exact FarCost.zero

private theorem zero_peak : s.Peak 0 N ε θ t := by
  intro z _ _
  rw [basic_zero]
  exact Jet.Cap.zero

theorem Pair.upgrade
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ W] [FiniteDimensional ℝ A]
    (h : s.Pair w w' N ε false t)
    (hi : s.Costs (w - w') N ε true 0)
    (hm : (w - w').Param ε true t)
    (hc' : s.Costs w' (N+20) 1 true t)
    (hp' : s.Peak w' (N+20) 1 true t)
    (hu : ∀ l : Level, Edge (w - w').u l (l.order N) ε true t)
    (hv : ∀ l : Level, Edge (s.v (w - w')) l (l.order N) ε true t)
    (ha : ∀ l : Level, Edge (w - w').a l (l.order N) ε true t)
    (hd : ∀ l : Level, Edge (s.deep (w - w')) l (l.order N) ε true t) :
    s.Costs (w - w') N ε true t ∧ s.Peak (w - w') N ε true t := by
  have diag : s.Pair w' w' (N+20) ε false t := { h with
    large := h.large.trans (Nat.le_add_right ..)
    follows := h.follows'
    costs := by rw [wave_self]; exact zero_costs
    costs' := hc'
    peak := by rw [wave_self]; exact zero_peak
    peak' := hp'
    param := by rw [wave_self]; exact zero_param }
  have costs := improve h
    (fun l => (hu l).energy (fits_far l) (h.costs.u l) (hi.u l))
    (fun l => (hv l).energy (fits_far l) (h.costs.v l) (hi.v l))
    (fun l => (ha l).energy (fits_transport l) (h.costs.a l) (hi.a l))
    (fun l => (hd l).energy (fits_deep l) (h.costs.deep l) (hi.deep l))
    (bulk_prices h.large h.tiny h.costs hc' (Pair.low h).1
      (Pair.low diag).2 h.param h.param')
  have hplus : s.Pair w w' N ε true t := { h with costs, param := hm }
  exact ⟨costs, (Pair.low hplus).1.peak⟩

end Law
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
