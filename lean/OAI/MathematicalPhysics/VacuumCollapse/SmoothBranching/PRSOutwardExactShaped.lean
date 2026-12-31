module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base

/-!
# Supported twisted gauge

`shaped` restricts the `shape` gauge to the subspace supported in a given ball
(of the spatial torus). Also the gain-test `Win` for a solver in this chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PRS

open Ultra Storm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

namespace Outward.Exact

def shaped (P : ℝ) (z : ℂ) (r : ℝ) (s : ℕ) : Gauge (Ground E) :=
  ⟨fun u a => InBall r u ∧ shape P z s u a⟩

section

variable {P r : ℝ} {z : ℂ} {u : Ground E} {a : ℝ} {s t : ℕ}

theorem shaped_mem :
    (shaped P z r s).mem u ↔ InBall r u ∧ (shape P z s).mem u :=
  exists_and_left

theorem shaped_lower (hu : shaped P z r s u a) (ht : t ≤ s) :
    shaped P z r t u a :=
  ⟨hu.1, shape_lower hu.2 ht⟩

theorem shaped_mem_lower (hu : (shaped P z r s).mem u) (ht : t ≤ s) :
    (shaped P z r t).mem u :=
  let ⟨_, h⟩ := hu
  ⟨_, shaped_lower h ht⟩

theorem shaped_valid [IsScalarTower ℝ ℂ E] : (shaped (E := E) P z r s).Valid :=
  shape_valid.pullOn (f := id) InBall.zero (fun _ _ => InBall.add)
    (fun a _ h => h.smul a) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

end

section

variable {R : Hy ℝ → Hy ℝ → Prop} {P r : Hy ℝ} {z : Hy ℂ}
    {u : Hy (Ground E)} {a : Hy ℝ}

theorem shaped_evValid [IsScalarTower ℝ ℂ E] {s : Hy ℕ} :
    EvValid (shaped (E := E) P z r s) :=
  .of_forall shaped_valid

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shaped_lower {s t : ℕ}
    (hu : GBound R (shaped P z r s) u a) (ht : t ≤ s) :
    GBound R (shaped P z r t) u a :=
  hu.map (.of_forall fun _ h => Exact.shaped_lower h ht)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.from_shaped {s : Hy ℕ}
    (hu : GBound R (shaped P z r s) u a) : GBound R (shape P z s) u a :=
  hu.map (.of_forall fun _ h => h.2)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.to_shaped {s : Hy ℕ}
    (hu : GBound R (shape P z s) u a) (hr : Ev (InBall r u)) :
    GBound R (shaped P z r s) u a :=
  hu.map (hr.mono fun h _ g => ⟨h, g⟩)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shaped_ball {s : Hy ℕ}
    (hu : GBound R (shaped P z r s) u a) : Ev (InBall r u) :=
  hu.mem.mono fun h => (shaped_mem.mp h).1

end

end Outward.Exact

open Outward.Exact

/-- High existence, plus a priori gain on every level through high. -/
structure Storm.Win (P : ℝ) (z : ℂ) (r : ℝ) (s : ℕ) (T : Ground E → Ground E) (C : ℝ) :
    Prop where
  ex : ∀ f, (shaped P z r (s - 1)).mem f →
    ∃ u, (shaped P z r s).mem u ∧ T u = f
  estimate : ∀ u, (shaped P z r s).mem u → (shaped P z r (s - 1)).mem (T u) →
    ∀ j < s, ∀ A, shaped P z r j (T u) A → shaped P z r (j + 1) u (C * A)

end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
