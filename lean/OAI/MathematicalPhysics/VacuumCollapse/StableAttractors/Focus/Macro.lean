module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory

/-!
# Macroscopic forcing

Interface between the ordinary linearized solver (possibly including
the macroscopic controller) and the formal coefficient recursion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Tail Aug Set
open Source (Config Profile)
variable {c : Config}

/-- Time behavior: either periodized, or (for pin variations)
zero through time zero. Used also on ambient extensions. -/
def Rhythm {E : Type*} [Zero E] (j : Job c) (pin : Bool) (f : X 4 → E) : Prop :=
  if pin then ∀ x : X 4, x 0 ≤ 0 → f x = 0
  else Cyl.Periodic f j.base.L

def Rhythm1 {E : Type*} [Zero E] (j : Job c) (pin : Bool) (f : ℝ → E) : Prop :=
  if pin then ∀ t ≤ 0, f t = 0
  else Function.Periodic f j.base.L

/-- Class of forcings for the macro solve. Lab accelerations; `smooth`
asks for wedge regularity after simple composition with the chart.
Away from the source it's unit-scale regularity, but the class
allows a high-order cusp tail. -/
structure MacroForce (j : Job c) (K : Scale) (pin : Bool) (f : ℋ TenF) : Prop where
  rhythm : Ev (Rhythm j pin f)
  cost : ∃ r : ℋ ℝ, K.Bd 0 r ∧ Ev (CBd (forceReg c) f r)
  smooth : Both K (fun G I z =>
    WSmooth G j.D I 1 (order c - 1) (z ∘ j.base.phi)) f

/-- A solution on the deck: rates fixed, profile change `μ`, metric and
slot changes `x`. Zero profile change required for pins. Satisfies
linearized equations *exactly*, including the feedback linearization.

Note the use of `LinClear`; besides regularity of the changes, this
asks for wedge estimates on the linearized cusp remainder. Such
regularity is how the profile gets encoded in a solution. -/
structure Restoration (j : Job c) (K : Scale) (pin : Bool) (f : ℋ TenF)
    (μ : ℋ Profile) (x : ℋ (Run c ℝ)) : Prop where
  profile : Ev (Source.Valid μ ∧ tsupport μ ⊆ j.box)
  fixed : pin = true → Ev (μ = 0)
  sym (y : ℋ (X 3)) : K.g.Sym ⊤ μ y 1 1
  metric : Ev (Rhythm j pin x.g)
  slots : Ev (Rhythm1 j pin x.slots)
  lin : Ev (j.base.Lin univ (0, μ, f) x)
  clear : Both K (fun G I (p : ℋ (Feed ℝ × Run c ℝ)) =>
    LinClear G j.root.v j.D j.base I 1 p.1 p.2) ((0, μ, f), x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
