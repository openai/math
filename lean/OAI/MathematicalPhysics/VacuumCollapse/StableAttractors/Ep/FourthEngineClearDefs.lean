module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase

/-!
# Clearance for interior tests (ETests.2)

The ordinary haze set collects the locations to avoid: the axis
and ruling lines. `Clear` asks for a margin with subpower inverse.
It makes sense anywhere. `ClearIn` is the more specific locus where
oscillatory tests will be run; here we ask also for a margin interior
to the level-20 wedge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Avoiding the set with clearance δ. -/
def avoids (s : Set (X 4)) (δ : ℝ) (x : X 4) : Prop :=
  ∀ y ∈ s, δ ≤ dist x y

def HaloFree (s : ℋ (Set (X 4))) (x : ℋ (X 4)) : Prop :=
  ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Lo 0 δ ∧ Ev (avoids s δ x)

variable [Epoch]

def darkAxis [Cur] : Set (X 4) :=
  wedge 55 \ Wpunct 55

def haze [Cur] : Set (X 4) :=
  darkAxis ∪ rulingSet Region.interior.rulings

def AxisClear (x : ℋ (X 4)) : Prop :=
  HaloFree darkAxis x

def Clear (x : ℋ (X 4)) : Prop :=
  HaloFree haze x

def ClearIn (x : ℋ (X 4)) : Prop :=
  Clear x ∧ ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Lo 0 δ ∧
    Ev (Metric.closedBall x δ ⊆ Wpunct 20)

/-- Small piece of geometry for working with the tests. -/
abbrev W20Inside : Prop := Ev (Wpunct 20 ⊆ work 20)

variable {x : ℋ (X 4)}

theorem ClearIn.mem (h : ClearIn x) : Ev (x ∈ Wpunct 20) := /-impl-/ by
  obtain ⟨_, δ, hp, _, ball⟩ := h
  exact (ball.and hp).mono fun h => h.1 (Metric.mem_closedBall_self h.2.le)

theorem ClearIn.mem_wedge (h : ClearIn x) : Ev (x ∈ wedge 20) := /-impl-/
  h.mem.mono fun hx => Wpunct_subset 20 hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
