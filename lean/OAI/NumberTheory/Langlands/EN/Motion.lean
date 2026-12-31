module

public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Partial register actions

Replication symmetries act even on unsplit states. To talk about action on
a specified register within a product, we pose the action on the **first**
register of an arbitrary pair (and use regrouping gates).

Actions in the presence of any number of spectators are covered: the last
register of the axioms is arbitrary, so may itself be a product.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C : Lab K}

/-- One partial-register motion, raw data. -/
structure Motion (G : Geo K) where
  left {A B : Lab K} : State G (A.prod B) → State G (A.prod B)

namespace Motion

instance : Monoid (Motion G) where
  one := ⟨fun x => x⟩
  mul f g := ⟨fun x => f.left (g.left x)⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

variable (m : Motion G)

/-- Action on the whole register, encoded by acting with singleton spectator. -/
def whole (x : State G A) : State G A :=
  push (.prodUnit A) (m.left (push (Gate.prodUnit A).symm x))

/-- Action on second of three registers. -/
def second (x : State G (A.prod (B.prod C))) : State G (A.prod (B.prod C)) :=
  push (.swap12 ..) (m.left (push (.swap12 A B C) x))

/-- Compatibility: actions on disjoint registers commute, also with a spectator. -/
def Compatible (n : Motion G) : Prop :=
  ∀ {A B C : Lab K} (x : State G (A.prod (B.prod C))),
    m.left (n.second x) = n.second (m.left x)

/-- Laws for a single motion. Compatibility (also self-compatibility) and
invertibility will be imposed separately.

`natural` includes both relabeling and commutation with gates on disjoint
registers. `spectator` includes the rule for acting on a split product,
by taking B a singleton. -/
structure Lawful : Prop where
  left_zero (A B : Lab K) : m.left (0 : State G (A.prod B)) = 0
  dist_left {A B : Lab K} (x y : State G (A.prod B)) : dist (m.left x) (m.left y) = dist x y
  left_warm {A B : Lab K} (x : State G (A.prod B)) (t : ℝ) :
    m.left (warm x t) = warm (m.left x) t
  natural {A B C D : Lab K} (e : Gate A C) (f : Gate B D) (x) :
    m.left (push (e.prod f) x) = push (e.prod f) (m.left x)
  spectator {A B C : Lab K} (x z) :
    m.left (push (.assoc A B C) (x ⊗ₑ z)) = push (.assoc A B C) (m.left x ⊗ₑ z)
  diagonal {A B C : Lab K} (x) :
    push (.assoc A B C) (m.left x) = m.left (m.second (push (.assoc ..) x))

end Motion
end OAI.NumberTheory.Langlands.EN
