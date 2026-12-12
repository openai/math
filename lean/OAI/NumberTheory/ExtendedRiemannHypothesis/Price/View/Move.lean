module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
public import Mathlib.Topology.Order.WithTop
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

/-!
# Movement with views

* Cost to copy locally held data to another site.
* Continuity of the general site map.
* Scaling site positions under a cold price.

More precise movement bounds for general site maps are available
directly via `Price.cost_map` and `Price.move`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor View

variable {S K X Y : Type} [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price

/-- Cost increase from moving one signal to another site. -/
theorem cost_move_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost (V ⊔ copy s f) T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  let g (x : X) := (V.encode x, f x)
  have hv (i : S) :
      (V.layout.prod (Layout.atom i Y)).view.comap g = V ⊔ copy i f := by
    ext; simp [g]
  rw [p.cost_realize _ _ (hv _), p.cost_realize _ _ (hv _)]
  by_cases h : push g T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← sub_le_iff_le_add']
  exact (abs_sub_le_iff.mp (p.move_leg ..)).2

/-- In particular one can freely start from an existing copy. -/
theorem cost_add_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) (hf : V.Has s f) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost V T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  simpa only [sup_eq_left.mpr hf.copy_le] using p.cost_move_copy V T f s t

theorem continuous_cost_map_real (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => (p.cost (V.map f) T).unbotD 0 := by
  simp only [cost_map]
  exact p.continuous_real_map ..

theorem continuous_cost_map (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => p.cost (V.map f) T := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h, continuous_const]
  simp only [p.val_eq_real _ h]
  exact WithBot.continuous_coe.comp (p.continuous_real_map ..)

end Price

theorem ColdPrice.cost_hom (p : ColdPrice K) (V : View Plane X) (T : X → K)
    {a : ℝ} (ha : 0 < a) :
    p.cost (V.map (a • ·)) T = scaleBot a (p.cost V T) := by
  rw [Price.cost_map, p.hom _ _ ha]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
