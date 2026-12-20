module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Adic
public import OAI.ArithmeticGeometry.FunctionField.LFunction
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic

/-!
# Untwisted tower
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Deep
open OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.A

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev towerModel : TowerModel ℓ 1 where
  F X n := EtID.reps.C X (ZMod (ℓ^n))
  lower X n := EtID.reps.mapC X ((ATower.base ℓ).map (Nat.le_succ n))
  coeff f _ := EtID.reps.pullC _ f
  tower X := OAI.NumberTheory.Transcendence.Et.tower X ℓ 1
  pull := OAI.NumberTheory.Transcendence.Et.pullTower ℓ 1
  iso X n := EtID.absolute.iso X (ZMod (ℓ^n)) 1
  iso_lower X n := EtID.absolute.post X ((ATower.base ℓ).map (Nat.le_succ n)) 1
  iso_pull f n := EtID.absolute.pull f (ZMod (ℓ^n)) 1

abbrev one : AdicOne ℓ where
  toAdic := (towerModel ℓ).adic
  iso X n := EtID.reps.iso X (ZMod (ℓ^n))
  transition X n :=
    (EtID.reps.iso X (ZMod (ℓ^(n+1)))).hom_inv_id_assoc
      ((Const X).map (Reduction ℓ n) ≫ (EtID.reps.iso X (ZMod (ℓ^n))).hom)
  canonical {X Y} f n :=
    ((Et.invImage f).star.mapIso (EtID.reps.iso Y (ZMod (ℓ^n)))).hom_inv_id_assoc
      (((Et.invImage f).constant _).hom ≫ (EtID.reps.iso X (ZMod (ℓ^n))).hom)

abbrev allPrimes : AllPrimes := one

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.A
