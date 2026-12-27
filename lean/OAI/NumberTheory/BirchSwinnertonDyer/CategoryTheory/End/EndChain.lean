module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain

/-! Endomorphism products as compositions, with explicit `coeHom`. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.End

attribute [-simp] End.one_def End.mul_def

open BSD

variable {C : Type*} [Category* C] {X : C} {n : ℕ}

theorem coeHom_prod_ofFn (f : Fin n → End X) :
    (List.ofFn f).prod.coeHom = chain (X := fun _ ↦ X) (fun i ↦ (f i.rev).coeHom) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, coeHom_mul, chain_snoc, ih]
    simp [src_eq, lastV_eq, Fin.rev_castSucc]

theorem coeHom_map_prod_ofFn {M : Type*} [Monoid M] {F : Type*} [FunLike F M (End X)]
    [MonoidHomClass F M (End X)] (ρ : F) (f : Fin n → M) :
    (ρ (List.ofFn f).prod).coeHom =
      chain (X := fun _ ↦ X) (fun i ↦ (ρ (f i.rev)).coeHom) := by
  rw [map_list_prod, List.map_ofFn, coeHom_prod_ofFn]
  rfl

theorem coeHom_pow (f : End X) (n : ℕ) :
    (f ^ n).coeHom = chain (X := fun _ ↦ X) (fun _ : Fin n ↦ f.coeHom) :=
  (chain_pow f n).symm

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
