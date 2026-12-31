module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Symbols for a priced predicate system

As well as one degree on each wire (generic object), we can carry variants on the
same wire, e.g. corresponding to bounded changes of local reference lattices.
Symbols are labels for these degrees. They add and multiply over the additive and
tensor structure on the wires. Instead of expressions we can use any small collection
with those operations. We also specify isomorphisms under which symbols at the ends
match (at least the structural ones); matching will give degree invariance.

Used in supplying the degree-extension step cited (SP 5.39) by Paper 1.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

universe u

/-- Labels for degrees on each wire of `C`. -/
structure Symbols (C : Ac.{u}) [Tensor C] where
  /-- The label set on each wire. -/
  sym : C → Type u
  /-- A distinguished (not necessarily neutral) label. -/
  base : ∀ X, sym X
  /-- Combining labels on summands. -/
  sum : ∀ {X Y}, sym X → sym Y → sym (bip X Y)
  /-- Combining labels on factors. -/
  tensor : ∀ {X Y}, sym X → sym Y → sym (X ⊗ₒ Y)
  sum_base : ∀ X Y, sum (base X) (base Y) = base _
  tensor_base : ∀ X Y, tensor (base X) (base Y) = base _
  /-- A predicate specifying which wire isomorphisms can transport labels. -/
  Match : ∀ {X Y}, IsoA X Y → sym X → sym Y → Prop
  match_refl : ∀ {X} (x : sym X), Match (.refl X) x x
  match_symm : ∀ {X Y} {x : sym X} {y : sym Y} {e}, Match e x y → Match e.symm y x
  match_trans : ∀ {X Y Z} {x : sym X} {y : sym Y} {z : sym Z} {e e'},
    Match e x y → Match e' y z → Match (e.trans e') x z
  match_sum : ∀ {X Y X' Y'} {x : sym X} {y : sym Y} {x' : sym X'} {y' : sym Y'} {e e'},
    Match e x y → Match e' x' y' → Match (bip.iso e e') (sum x x') (sum y y')
  match_tensor : ∀ {X Y X' Y'} {x : sym X} {y : sym Y} {x' : sym X'} {y' : sym Y'} {e e'},
    Match e x y → Match e' x' y' →
    Match (e.tensor e') (tensor x x') (tensor y y')
  match_base : ∀ {X Y} (e : IsoA X Y), Match e (base _) (base _)
  match_swap : ∀ {X Y} (x : sym X) (y : sym Y), Match (bip.swap X Y) (sum x y) (sum y x)
  match_assoc : ∀ {X Y Z} (x : sym X) (y : sym Y) (z : sym Z),
    Match (bip.assoc X Y Z) (sum (sum x y) z) (sum x (sum y z))
  match_tBraid : ∀ {X Y} (x : sym X) (y : sym Y),
    Match (tBraid X Y) (tensor x y) (tensor y x)
  match_tAssoc : ∀ {X Y Z} (x : sym X) (y : sym Y) (z : sym Z),
    Match (tAssoc X Y Z) (tensor (tensor x y) z) (tensor x (tensor y z))
  match_tLUnit : ∀ {X} (x : sym X),
    Match (tLUnit X) (tensor (base _) x) x
  match_tRUnit : ∀ {X} (x : sym X),
    Match (tRUnit X) (tensor x (base _)) x
  match_bipIsoLeft : ∀ {X Y Z} (x : sym X) (y : sym Y) (z : sym Z),
    Match ((tLeft X).bipIso Y Z) (tensor x (sum y z)) (sum (tensor x y) (tensor x z))
  match_bipIsoRight : ∀ {X Y Z} (x : sym X) (y : sym Y) (z : sym Z),
    Match ((tRight Z).bipIso X Y) (tensor (sum x y) z) (sum (tensor x z) (tensor y z))

/-- Only one label at each wire. -/
def Symbols.trivial (C : Ac) [Tensor C] : Symbols C where
  sym _ := PUnit
  base _ := ⟨⟩
  sum _ _ := ⟨⟩
  tensor _ _ := ⟨⟩
  sum_base _ _ := rfl
  tensor_base _ _ := rfl
  Match _ _ _ := True
  match_refl _ := ⟨⟩
  match_symm _ := ⟨⟩
  match_trans _ _ := ⟨⟩
  match_sum _ _ := ⟨⟩
  match_tensor _ _ := ⟨⟩
  match_base _ := ⟨⟩
  match_swap _ _ := ⟨⟩
  match_assoc _ _ _ := ⟨⟩
  match_tBraid _ _ := ⟨⟩
  match_tAssoc _ _ _ := ⟨⟩
  match_tLUnit _ := ⟨⟩
  match_tRUnit _ := ⟨⟩
  match_bipIsoLeft _ _ _ := ⟨⟩
  match_bipIsoRight _ _ _ := ⟨⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
