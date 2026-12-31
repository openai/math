module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroTwin

/-!
# Common interfaces for the local tests and the cavity lift

We test the local diagonal wave and (for mixed estimates on the nominal
job) the coupled pair. `Source` and `Reply` describe inputs and partial
outputs on a window; estimates are exponentially weighted even though
performed on windows. There's no periodic or twisted-periodic condition
on the fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Ep (K)
open scoped ContDiff

namespace Job

abbrev Field (j : Job) := X 4 → j.Idx → ℝ
abbrev Pair (j : Job) := Twin.Field j.Idx ℝ

/-- Local diagonal wave operator. -/
def op [Epoch] [Cur] (j : Job) : j.Field → j.Field :=
  Twin.single (j.shape.wave Region.interior.frozen Region.interior.actual)

end Job

/-- Loss for a cavity lift. -/
@[price_unfold] def liftFee [Epoch] (x : ℝ) : ℝ :=
  0.00000001 + Epoch.big 2500000 * x

/-- Cavity lift (EFill). Allows replacing a wave solve on the full domain
by the problem on the wedge, without disturbing source classifications.
Optionally request preservation of vanishing on a given past prefix. -/
def Lifts [Epoch] (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (a : ℝ), a ∈ ({20, 50} : Set ℝ) →
    ∀ (x c : ℝ), 4 * Ep.p ≤ x → x ≤ Epoch.big 700000 →
      ∀ (u f : ℋ j.Field) (ret : Bool) (t : ℋ ℝ),
        (wed a γ).Band j.order x c u →
        (full a γ).Band j.order x c f →
        (wed a γ).Null (j.op u - f) →
        (ret = true → ((wed a γ).through t).Null u ∧ ((full a γ).through t).Null f) →
        ∃ v : ℋ j.Field,
          (full a γ).Band j.order (x + Ep.p / 100) (c + liftFee x) v ∧
          (wed a γ).Null (v - u) ∧
          (full a γ).Null (j.op v - f) ∧
          (ret = true → ((full a γ).through t).Null v)

/-- Window scale. -/
def length : ℋ ℝ := (Real.log K.val)^100

/-- Time support on a window around o. The rough jobs test the
additional condition to start no earlier than a. -/
structure Timed (j : Job) (r : ℝ) (o a : ℋ ℝ)
    {E : Type} [Zero E] (u : ℋ (X 4 → E)) : Prop where
  window : Ev (tsupport u ⊆ {x | |x 0 - o| ≤ r * length})
  past : j.rough → Ev (tsupport u ⊆ {x | a ≤ x 0})

/-- Stronger past support, asked for slow returns. -/
def Delayed (j : Job) (a : ℋ ℝ) {E : Type} [Zero E] (u : ℋ (X 4 → E)) : Prop :=
  j.rough → ∃ δ : ℋ ℝ,
    Ev (0 < δ) ∧ K.Lo 0 δ ∧ Ev (tsupport u ⊆ {x | a + δ ≤ x 0})

variable [Epoch]

/-- Common input hypothesis for local tests. -/
structure Source (j : Job) (γ : ℋ ℝ) (x c r : ℝ) (o a : ℋ ℝ)
    (f : ℋ j.Pair) : Prop where
  band : (Ep.globalV γ).Band j.order x c f
  smooth : Ev (ContDiff ℝ ∞ f)
  timed : Timed j r o a f

/-- Common response bounds: the displacement u and a reserved slow source g
on wedge w. The equation itself is given separately, as some solves have an
additional displacement piece at a higher price and others an additional source
in an improved location. -/
structure Reply (j : Job) (γ : ℋ ℝ) (w x c r : ℝ) (o a : ℋ ℝ)
    (u g : ℋ j.Pair) : Prop where
  field : (wed w γ).Band j.order x c u
  slow : (wed w γ).Band j.order slowCut c g
  timed : Timed j r o a u
  timedSlow : Timed j r o a g
  delay : Delayed j a g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
