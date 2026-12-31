module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorNominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase

/-!
# The nominal inverse in powers (basic interface)

On bounded-band working-cylinder histories with frames and scale sequence,
the nominal operator has a two-sided inverse in powers. Though algebraically
this need not be implemented as an internal function, it's convenient for
applications (and possible by a saturation argument).

Here and in later nominal estimates the caller supplies no weights.
Both operators respect macroscopic causality and epoch translations.

The main result here (`EngineInverse respond`, under `Usually`) is proved
in Interior.Inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

@[expose] section

variable [Epoch]

/-- Working cylinder with both discrete streams. -/
def engineV : SView := stateV (workV 20)

/-- Price and algebra for a linear operator in powers. -/
structure EngineMap (loss : ℝ) (L : ℋ (XState → XState)) : Prop where
  band : ∀ {x c : ℝ}, eps0 ≤ x → x ≤ 1 → ∀ {u : ℋ XState},
    engineV.Band root x c u → engineV.Band root x (c + loss) (L u)

  cap : ∀ {x : ℝ}, eps0 ≤ x → x ≤ 1 → ∀ {u : ℋ XState},
    engineV.Cap x u → engineV.Cap x (L u)

  add : ∀ {u v : ℋ XState}, engineV.Cap 1 u → engineV.Cap 1 v →
    engineV.Null (L (u + v) - (L u + L v))

  smul : ∀ {u : ℋ XState} {c : ℋ ℝ}, engineV.Cap 1 u → K.Modt c →
    engineV.Null (L (c • u) - c • L u)

  sync : ∀ {u v : ℋ XState}, engineV.Cap 1 u → engineV.Cap 1 v → ∀ {τ : RefTime},
    τ.SyncState (workV 20) u v → τ.SyncState (workV 20) (L u) (L v)

  congr : ∀ {u v : ℋ XState}, engineV.Cap 1 u → engineV.Null (u - v) →
    engineV.Null (L u - L v)

  null : ∀ {u : ℋ XState}, engineV.Null u → engineV.Null (L u)

/-- Basic inversion properties. -/
structure EngineInverse (R : ℋ (XState → XState)) : Prop where
  forward : EngineMap (0.001 * b) nominal
  response : EngineMap (2.07 * b) R
  right : ∀ {u : ℋ XState}, engineV.Cap 1 u → engineV.Null (nominal (R u) - u)
  left : ∀ {u : ℋ XState}, engineV.Cap 1 u → engineV.Null (R (nominal u) - u)

end

/-- An internal representative of the nominal inverse. -/
def respond [Epoch] : ℋ (XState → XState) :=
  @Classical.epsilon (ℋ (XState → XState)) _ EngineInverse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
