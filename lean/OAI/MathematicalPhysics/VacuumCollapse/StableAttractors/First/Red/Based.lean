module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config

/-!
# Basic projections from the admissibility conditions

On sequences with uniform bound: the metric bounds and period positivity
can be used without paying attention to the particular bound constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

public section

variable {s : ℝ} {n : ℕ} {k : ℋ ℕ} {g : ℋ Met} {a : ℋ Anchor}

theorem Based.pos (h : Based k s g) : Ev (0 < k) :=
  h.elim fun _ w => w.mono fun b => b.pos

theorem Based.bounded (h : Based k s g) : Gear.Bounded k s g := by
  obtain ⟨K, h⟩ := h
  have hk : 1 ≤ K := Ev.const_iff.mp (h.mono fun b => b.one_le)
  refine ⟨K, lt_of_lt_of_le zero_lt_one hk, ?_⟩
  evt [h]
  rw [mul_one]
  exact ⟨h.has, h.ub⟩

theorem Roomy.based (h : Roomy n k g) : Based k (n+1) g :=
  h.imp fun _ w => w.mono fun b => b.toBase

theorem Moored.based (h : Moored n k a) : Based k (fuel n) a.g :=
  h.imp fun _ w => w.mono fun b => b.toBase

theorem Dock.moored {k : ℕ} {a : Anchor} {K : ℝ} (h : Dock n k a K) : Moored n k a :=
  ⟨K, Ev.all h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
