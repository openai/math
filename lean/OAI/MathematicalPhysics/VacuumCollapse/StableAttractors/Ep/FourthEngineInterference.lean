module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs

/-!
# Interference terms in the solution engine (EEngine)

Contract needed to bound an engine step (EIClose, EHits). Rather than
run a separate Picard iteration here, the engine step is combined with
the outer-loop iteration of Close. This reduces the information we
need on the linear part of the interference. In particular for sharp bounds we test
the interference just at zero and at inputs with specific entry
quietness up to a remainder.

The radius σ in this contract will be the geometry-chosen
`Ep.bendRadius`. The input h is the increment at gStar; ℓ takes this
input (thus `ℓ 0` is interference on the nominal metric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch]

/-- Primary contribution to interference on the nominal metric. A
finite sum over the two classes of contributions is allowed; in
particular we can group bends into bins by remaining duration. -/
inductive Primary (σ : ℋ ℝ) : (ℋ TenF) → Prop where
  | clear {a₀ : ℋ TenF} :
      (workV 20).Band root 0.0501 (-1.98 * b) a₀ →
      Located Clear a₀ →
      ((workV 20).restrict ClearIn).Cap (1.051 * a) a₀ →
      Primary σ a₀
  | bend (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 1.2) {a₀ : ℋ TenF} :
      (workV 20).Band root 0.0501 (-1.98 * (1 + d) * b) a₀ →
      Located (NearBend (d + 0.004) (σ / 2)) a₀ →
      Primary σ a₀
  | add {s t : ℋ TenF} : Primary σ s → Primary σ t → Primary σ (s + t)

/-- Approximation which doesn't launch long runs at clear points. -/
structure Approximant (h h' : ℋ TenF) : Prop where
  band : (workV 20).Band root 0.051 (-1.69 * b) h'
  close : (workV 20).Band root 0.051 (-1.965 * b) (h - h')
  quiet : ∀ i, NoEntry 1.04 (fun y => h' y i)

/-- Contract for the interference at bend radius σ and cap x:
cap bound, fixed decomposition at nominal, and a sharp step test
on change given a special approximant. -/
structure Interference (σ : ℋ ℝ) (x : ℝ) (ℓ : ℋ (TenF → TenF)) : Prop where
  cap : ∀ h : ℋ TenF,
    (workV 20).Band root x (-1.69 * b) h →
    (workV 20).Cap x (ℓ h)
  base : ∃ s : ℋ TenF, Primary σ s ∧
    (workV 20).Band root 0.0501 (-4.1 * b) (ℓ 0 - s)
  step : ∀ h h' : ℋ TenF,
    (workV 20).Band root x (-1.69 * b) h →
    Approximant h h' →
    ∃ s t : ℋ TenF,
      (workV 20).Band root 0.053 (-3.4 * b) s ∧ Located Clear s ∧
      (∀ i, NoEntry 1.04 (fun y => s y i)) ∧
      (workV 20).Band root 0.053 (-3.4 * b) t ∧ Located (NearBend 1.1 (4 * σ)) t ∧
      (workV 20).Band root 0.053 (-3.92 * b) (ℓ h - ℓ 0 - s - t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
