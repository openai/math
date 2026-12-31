module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Timing of the choices

We can fix high order `n` (ample for angular regularity, fluid retraction,
statistical approximation, geometric transfer and host preparation)
and the geometry parameter `G` in advance. This allows all reserve orders
and neck models to be sought independently of `α` and `S`.

`Timing.ev` packages the quantitative requirement on the final classical
existence argument: ask for order `n`; it suffices to get what is wanted
for small α then large S, imposing explicit order inequalities on the
turf as well, with no dependence on its even larger parameters.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

open scoped Ultra.UPar

open Filter Ultra

/-- Geometry parameter fixed and early turf orders covered by n. -/
structure Ahead (n G : ℕ) (θ : Turf) : Prop where
  valid : θ.Valid
  graph : θ.G = G
  W : θ.W ≤ n
  enough : 101 * θ.M ≤ n

/-- Order of choices (the last argument of P is the desired order). -/
def Timing (P : Turf → ℕ → Prop) : Prop :=
  ∀ n G : ℕ, 24 ≤ G → G ≤ n → ∀ᶠ a in atTop, ∀ᶠ S in atTop,
    ∀ θ : Turf, Ahead n G θ → θ.a = a → θ.S = S → P θ n

open Param

private theorem late {k l : ℕ} {A : Type} {x : Hy A} {r : Hy ℕ}
    (P : A → ℕ → Prop) (hx : Std k x) (hl : k < l)
    (hr : Ev (giant l ≤ r)) (h : Ev (∀ᶠ a in atTop, P x a)) : Ev (P x r) := by
  let f (x : A) := Classical.epsilon fun b => ∀ a : ℕ, b ≤ a → P x a
  filter_upwards [hr, h, (hx.map f).lt_giant hl] with i hr h hi
  have hgood : ∀ a, f x ≤ a → P x a :=
    Classical.epsilon_spec (eventually_atTop.mp h)
  exact hgood _ (hi.le.trans hr)

theorem Timing.ev {P} (hp : Timing P) : Ev (P turf (giant 500)) := by
  let R (n G a S : ℕ) := ∀ θ : Turf, Ahead n G θ → θ.a = a → θ.S = S → P θ n
  have h : Ev (R (giant 500) turf.G turf.a turf.S) := by
    apply late (x := (giant 500, turf.G, turf.a)) (fun z => R z.1 z.2.1 z.2.2) _
      (by decide : 1000 < 2000) (by upar)
    · apply late (x := (giant 500, turf.G)) (fun z a => ∀ᶠ S in atTop, R z.1 z.2 a S) _
        (by decide : 500 < 1000) (by upar)
      · filter_upwards [show Ev (24 ≤ turf.G ∧ turf.G ≤ giant 500) from by upar] with i hi
        exact hp _ _ hi.1 hi.2
      · upar
    · upar
  filter_upwards [h, turf_valid, show Ev (turf.W ≤ giant 500 ∧ 101*turf.M ≤ giant 500)
    from by upar] with i h hv hh
  exact h _ ⟨hv, rfl, hh.1, hh.2⟩ rfl rfl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
