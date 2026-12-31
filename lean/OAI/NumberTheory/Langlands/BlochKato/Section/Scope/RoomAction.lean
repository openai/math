module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Room
public import OAI.NumberTheory.Langlands.Mark.Action

/-!
# Symmetries of a local room

Canonically induced isometric actions of the wire permutations and marker
circuits. These are defined even for invalid scopes or inappropriate
actions downstairs, but may then be trivial.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open ArithmeticIntersections.Packet Mark

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W] (R : Scope L W)

/-- Invariance of the scope lattice data under a group action. Does not
include specialization strips. -/
structure Invariant (G : Type) [Group G] [MulAction G W] : Prop where
  sees_smul (g : G) {u} (hu : R.Sees u) : R.Sees (g • u)
  height_smul (g : G) {u} (hu : R.Sees u) : R.height (g • u) = R.height u
  smul_base (g : G) (t) : R.Same (g • R.base t) (R.base t)
  smul_slide (g : G) {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) :
    R.Same (g • R.slide u t) (R.slide (g • u) t)
  smul_inf (g : G) (u v : W) : g • (u ⊓ v) = g • u ⊓ g • v

/-- Agreement on raw points and isometry. -/
structure Induces (G : Type) [Group G] [MulAction G W]
    (a : MulAction G R.Room) : Prop where
  smul_pt (g : G) (u) : g • R.pt u = R.pt (g • u)
  smul_zero (g : G) : g • (0 : R.Room) = 0
  dist_smul (g : G) (p q : R.Room) : dist (g • p) (g • q) = dist p q

open Classical in
@[instance_reducible]
def liftAction (G : Type) [Group G] [MulAction G W] : MulAction G R.Room :=
  if h : ∃ a, R.Induces G a then h.choose
  else { smul := fun _ p => p, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }

instance [MulAction Sym W] : MulAction Sym R.Room := R.liftAction Sym
instance [MulAction Circuit W] : MulAction Circuit R.Room := R.liftAction Circuit

theorem liftAction_zero (G : Type) [Group G] [MulAction G W] (g : G) :
    letI := R.liftAction G
    g • (0 : R.Room) = 0 := by
  by_cases h : ∃ a, R.Induces G a
  · rw [liftAction, dite_eq_left h]
    exact h.choose_spec.smul_zero g
  · rw [liftAction, dite_eq_right h]
    rfl

theorem liftAction_dist (G : Type) [Group G] [MulAction G W] (g : G) (p q : R.Room) :
    letI := R.liftAction G
    dist (g • p) (g • q) = dist p q := by
  by_cases h : ∃ a, R.Induces G a
  · rw [liftAction, dite_eq_left h]
    exact h.choose_spec.dist_smul g p q
  · rw [liftAction, dite_eq_right h]
    rfl

class ActionAPI : Prop where
  induced {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W] {R : Scope L W}
      (h : R.Valid) (G : Type) [Group G] [MulAction G W] :
    R.Invariant G → R.Induces G (R.liftAction G)

theorem Valid.induced [ActionAPI] {R : Scope L W} (h : R.Valid) (G : Type) [Group G] [MulAction G W] :
    R.Invariant G → R.Induces G (R.liftAction G) :=
  ActionAPI.induced h G

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
