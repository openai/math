module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pairing
public import OAI.NumberTheory.BSD.C05.Grid.Pair.WidthLift

/-!
# Probe geometry: axes for two pairs and one pair
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe

abbrev Ax := DPure (Fin 2)
abbrev Line := DPair Unit Unit

def two : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then .inl () else .inr ()
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

@[simp] theorem two_inl (x : Unit) : two (.inl x) = 0 := rfl
@[simp] theorem two_inr (x : Unit) : two (.inr x) = 1 := rfl

def combine : DEquiv (DSum Line Line) Ax := dpair two two
def split : DSplit Line Line Ax := combine.toIso

theorem split_false : split false = .reindex two := rfl
theorem split_true : split true = .reindex two := rfl

theorem split_dual : split true = (split false).dual := (QIso.reindex_dual two).symm

theorem split_joinPair :
    split.joinPair (DPairing.std Unit) (DPairing.std Unit) = DPairing.std (Fin 2) :=
  DPairing.joinPair_std (split false) (split true) split_dual

@[simp] theorem split_scale : split.scale = 1 := combine.toIso_scale

end OAI.NumberTheory.BSD.C05.Probe
