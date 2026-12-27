module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrDer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const

/-!
# Frobenius pullback of a map to/from a constant
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

variable {X : Land} {k : Type} [Field k] [Finite k]
  (f : X ⟶ spec k)

@[reassoc]
theorem frDer_const (M : DG) (b : M.BddBelow) :
    frDer f (const X M b) = 𝟙 (const X M b) := by
  rw [frDer, frRaw, ← dcl_rid]
  congr 1
  ext
  rw [frMove_apply, fly_const]
  rfl

@[reassoc]
theorem frEnd_const (M : DG) (b : M.BddBelow) :
    frEnd (const (spec k) M b) = 𝟙 _ := by
  rw [frEnd, frEndRaw, ← dcl_rid]
  congr 1
  ext
  rw [frMove_apply, fly_const]
  rfl

@[reassoc]
theorem frDer_constant (T : Type) [AddCommGroup T] :
    frDer f (constant X T) = 𝟙 (constant X T) := frDer_const ..

@[reassoc]
theorem frEnd_constant (T : Type) [AddCommGroup T] :
    frEnd (constant (spec k) T) = 𝟙 _ := frEnd_const ..

variable {A : Box (spec k)} {T : Type} [AddCommGroup T]

@[reassoc]
theorem pb_Frob (s : pull f A ⟶ constant X T) :
    pb (Frob f) s = reindex (Frob_over f) A ≫ pb f (frEnd A) ≫ s := by
  rw [← Category.assoc, ← frDer_base, frDer_nat, frDer_constant]
  exact (Category.comp_id (pb (Frob f) s)).symm

@[reassoc]
theorem pb_Frob_cotr (s : constant X T ⟶ pull f A) :
    pb (Frob f) s ≫ reindex (Frob_over f) A ≫ pb f (frEnd A) = s := by
  rw [← frDer_base, ← frDer_nat, frDer_constant]
  exact Category.id_comp s

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
