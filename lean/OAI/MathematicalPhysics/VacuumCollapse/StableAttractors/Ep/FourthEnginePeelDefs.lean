module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

/-!
# Peel support and entry tests (EPath, EHits)

Peeled fields witness amplification that had to use a lot of the
wire's duration, leaving little remaining. For the second-hit test,
what matters is how they pair against the waves for *another* run
requesting high amplification. One threshold suffices for this
interaction here, so the support and peel test are stated only for
the short remaining duration bound 1.025 * b * log K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fourth.WTest

variable [Epoch]

/-- Located in the indicated region: negligible through every fixed
order everywhere else in the work cylinder (including smoothness). -/
def Located {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : (ℋ (X 4)) → Prop) (f : ℋ (X 4 → F)) : Prop :=
  ((workV 20).restrict (fun x : ℋ (X 4) => ¬ p x)).Null f

/-- No non-negligible entry pairing at threshold d in clear interior patches. -/
def NoEntry (d : ℝ) (f : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), ClearIn x → ∀ φ : ℋ (X 4 → ℝ), EntryWave d x φ →
    Quiet x φ (fun y => (f y : ℂ))

/-- Region allowed for a peeled field: clear unless near bends; when
near bends, some nearby bend must have short remaining duration. -/
def PeelZone (σ : ℋ ℝ) (x : ℋ (X 4)) : Prop :=
  Ev (x ∈ wedge 20) ∧
  AxisClear x ∧
  (¬ NearAny σ x → Clear x) ∧
  (NearAny (3 * σ) x → NearBend 1.025 (4 * σ) x)

/-- Located in `PeelZone`, and away from bends (on test patches)
made up of peel waves in the weak sense of `Span`. -/
structure Peeled (σ : ℋ ℝ) (f : ℋ (X 4 → ℝ)) : Prop where
  loc : Located (PeelZone σ) f
  span : ∀ x : ℋ (X 4), ClearIn x → ¬ NearAny σ x →
    Span x (PeelWave 1.025 x) (fun y => (f y : ℂ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
