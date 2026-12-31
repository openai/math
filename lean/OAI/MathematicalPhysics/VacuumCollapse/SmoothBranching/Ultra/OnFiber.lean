module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Working on individual fibers

For interfacing nonstandard limit arguments with classical ones:
state a filter theorem *internally*, along the conditional filter
`onFiber k`. Then `Ev (Tendsto @x (onFiber k) l)` corresponds exactly
to `NearAt k l x` (for standard `l`).

When many families of objects converge jointly this can be
particularly convenient, since the same filter serves for all the
limits. For example one may pass to `onFiber k`, apply classical
theorems about convergence of flows, and pass back.

* `h.fiber k` lifts an ordinary eventual fact onto fibers;
* `h.fiber_eq` for `h : Std k x` lets one treat a standard object
  as constant;
* `fiber_ev` and `fiber_near` etc. go both ways.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

open Budget Filter
open scoped Topology

/-- The ultrafilter given level k (as a filter). -/
abbrev onFiber (k : ℕ) : Hy (Filter UIdx) :=
  ↑(Frame.given k inferInstance)

variable {k : ℕ} {α : Type*} {p : Hy Prop} {x : Hy α}

theorem fiber_ev (k : ℕ) :
    Ev (∀ᶠ j in onFiber k, @p j) ↔ Ev p :=
  ev_given k

theorem Ev.fiber (k : ℕ) (hp : Ev p) : Ev (∀ᶠ j in onFiber k, @p j) :=
  (fiber_ev k).mpr hp

theorem Std.fiber_eq (hx : Std k x) :
    Ev (∀ᶠ j in onFiber k, @x j = x) :=
  hx.given_eq

theorem std_onFiber : Std k (onFiber k) :=
  .of_fiber fun _ _ h => by simp [onFiber, Frame.given_eq_of_mem h]

theorem fiber_near {l : Hy (Filter α)} (hl : Std k l) :
    Ev (Tendsto @x (onFiber k) l) ↔ NearAt k l x :=
  (nearAt_iff hl).symm

theorem fiber_nhds [PseudoMetricSpace α] {a : Hy α} (ha : Std k a) :
    Ev (Tendsto @x (onFiber k) (𝓝 a)) ↔ dist x a ≺[level k] 1 :=
  (fiber_near (ha.map _)).trans (nearAt_nhds_iff ha)

theorem fiber_real {x a : Hy ℝ} (ha : Std k a) :
    Ev (Tendsto @x (onFiber k) (𝓝 a)) ↔ x - a ≺[level k] 1 :=
  (fiber_near (ha.map _)).trans (nearAt_real_iff ha)

theorem fiber_zero {x : Hy ℝ} :
    Ev (Tendsto @x (onFiber k) (𝓝 0)) ↔ x ≺[level k] 1 := by
  simpa only [sub_zero] using fiber_real (k := k) (x := x) (.const 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
