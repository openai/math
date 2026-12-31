module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Partial swap and spectator descent

Abstract hypotheses and conclusion for the second half of
`realization:En:swap` (P1).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}

/-- Exchange the spectators. -/
def swapPad (A B : Lab K) :
    Gate ((A.prod B).prod B) ((A.prod B).prod B) :=
  (Gate.assoc A B B).trans
    (((Gate.refl A).prod (.swap B B)).trans (Gate.assoc A B B).symm)

@[simp]
lemma swapPad_apply (A B : Lab K) (x : (A.prod B).prod B) :
    swapPad A B x = ((x.1.1, x.2), x.1.2) := rfl

/-- Exchange the first registers between two copies. -/
def swapFirst (A B : Lab K) :
    Gate ((A.prod B).prod (A.prod B)) ((A.prod B).prod (A.prod B)) where
  toEquiv := {
    toFun := fun ((a, b), (c, d)) ↦ ((c, b), (a, d))
    invFun := fun ((a, b), (c, d)) ↦ ((c, b), (a, d))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }
  isMap' :=
    let l := IsMap.fst (A.prod B) (A.prod B)
    let r := IsMap.snd (A.prod B) (A.prod B)
    (r.fst_comp.pair l.snd_comp).pair (l.fst_comp.pair r.snd_comp)

@[simp]
lemma swapFirst_apply (A B : Lab K) (x : (A.prod B).prod (A.prod B)) :
    swapFirst A B x = ((x.2.1, x.1.2), (x.1.1, x.2.2)) := rfl

/-- Unlimited spectators: given a label we can find a larger one, from
which it is possible to peel off arbitrarily many copies. -/
def Absorb (K : LabelKit) : Prop :=
  ∀ B : Lab K, ∃ W : ℕ → Lab K, ∀ n, Nonempty (Gate (W n) (B.prod (W (n + 1))))

/-- Descent if two padded placements agree. -/
def PadDescend (G : Geo K) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)),
    push (swapPad A B) (x ⊗ₑ 0) = x ⊗ₑ 0 → ∃ y, x = y ⊗ₑ 0

/-- Product splitting when the square has a partial swap symmetry. -/
def SwapSplit (G : Geo K) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)),
    push (swapFirst A B) (x ⊗ₑ x) = x ⊗ₑ x → ∃ y z, x = y ⊗ₑ z

end OAI.NumberTheory.Langlands.EN
