module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScript

/-!
# Single-slot script lemma

Companion to `PlantTwist.raw`. For loads on a single slot, the cap
is invariant through raw scripts; also support on the corresponding
harmonics and low, and plot behavior through an arc parametrization.
The improved cap hypotheses are at the center of the arc (fields
named `zero`) and we get cap conclusions there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth Cell
variable [Epoch]

structure SingleLoad (c : ℋ Cell) (y : ℝ) (p : ℋ Port) (u : ℋ (ℝ → Feed)) : Prop where
  bound : ∃ b, ∀ t : ℋ ℝ, K.Bd 0 t → Fed c.inputs 0.051 b (u t)
  plots : FedPlots c.inputs .arc u
  /-- Other slots unlit. -/
  only (t : ℋ ℝ) : K.Bd 0 t →
    ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → Ev (i ≠ c.slot p) → K.TrVanish (u t i)
  zero : ∃ b, Fed c.inputs y b (u 0)

structure SingleLaw (c : ℋ Cell) (y : ℝ) (p : ℋ Port) (v : ℋ (ℝ → Scalar)) : Prop where
  plots (q : ℋ Far.Charge) : Ev (q ∈ carrier.charges) →
    (view c).Plot .arc (fun t => v t q)
  only (t : ℋ ℝ) : K.Bd 0 t → ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) →
    Ev (¬(q = .lf ∨ ∃ n, q = .harm p n)) → (view c).Null (v t q)
  cap (q : ℋ Far.Charge) : Ev (q ∈ carrier.charges) →
    PlantCap c y (v 0 q)

class SingleTwist : Prop where
  law {c : ℋ Cell} {y : ℝ} (hy : a ≤ y ∧ y ≤ 0.051)
      (hc : FineScene c)
      {p : ℋ Port} (hp : Ev (c.Has p))
      {f : ℋ (ℝ → LF)}
      (good : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood 0.051 1.001 (f t))
      (plots : lfView.Plot .arc f) (zero : LFGood y 1.001 (f 0))
      {v : ℋ (ℝ → Scalar)}
      (ready : Cell.Ready c (fun t => K.Bd 0 t) v)
      (script : Script c (fun t => K.Bd 0 t) f (SingleLoad c y p) (fun _ => False) v) :
    SingleLaw c y p v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
