module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Long-period limits at fixed trial prefix

`last b p` reinstantiates Trial with given last two parameters (constant-"bank"
and period-length parameters). Several limit statements about the macro family
are uniform even as both of those parameters tend to infinity without further
relations. This formulation, e.g., lets us apply `lastly` for a uniform bound with
`bank` as the bound.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Filter

abbrev last [t : Trial] (b p : ℕ) : Trial := {t with b, p}

abbrev Large (p : ℋ ℕ) := Tendsto @p curU atTop

private theorem two_large (P : ℕ → ℕ → Prop)
    (h : ∀ b p : ℋ ℕ, Large b → Large p → Ev (P b p)) :
    ∀ᶠ b in atTop, ∀ᶠ p in atTop, P b p := by
  have : ∀ᶠ x in atTop ×ˢ atTop, P x.1 x.2 :=
    eventually_of_follows fun x hx => h _ _ hx.fst hx.snd
  exact this.curry

/-- To prove a usual statement it suffices, at the usual prefix,
to check sequences of reinstantiations with both final parameters large. -/
theorem lastly {P : [Trial] → Prop}
    (h : UsuallyT (∀ b p : ℋ ℕ, Large b → Large p → Ev (fun [Cur] => @P (last b p)))) :
    UsuallyT P := by
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map] at *
  iterate 4
    refine h.mono fun _ h => ?_
  obtain ⟨_, h⟩ := h.exists
  obtain ⟨_, h⟩ := h.exists
  exact two_large _ h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
