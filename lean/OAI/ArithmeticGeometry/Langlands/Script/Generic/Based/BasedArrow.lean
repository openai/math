module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Operations on arrow families
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED
open scoped NumberTheory.Langlands.Ac Scalar

namespace Based

open NumberTheory.Langlands

variable {X : Type} {V : Submodule K0 (X → K0)}

theorem sums {A : Type*} [AddCommGroup A] [Module K0 A] {J : Type*} [Fintype J]
    {p : J → X → A} (h : ∀ j, Based V (p j)) :
    Based V (fun x => ∑ j, p j x) := by
  convert sum (s := Finset.univ) (fun j _ => h j) using 1
  funext
  rw [Finset.sum_apply]

variable {C : Ac} [Scalar C] {A B D : C} {f : X → Mor A B}

theorem pre (hf : Based V f) (g : Mor D A) : Based V (fun x => g ≫ₐ f x) :=
  hf.map { toFun := fun a => g ≫ₐ a
           map_add' := fun _ _ => Mor.seq_add ..
           map_smul' := fun _ _ => Scalar.seq_smul .. }

theorem post (hf : Based V f) (g : Mor B D) : Based V (fun x => f x ≫ₐ g) :=
  hf.map { toFun := fun a => a ≫ₐ g
           map_add' := fun _ _ => Mor.add_seq ..
           map_smul' := fun _ _ => Scalar.smul_seq .. }

theorem pair {g : X → Mor A D} (hf : Based V f) (hg : Based V g) :
    Based V (fun x => bip.lift (f x) (g x)) :=
  (hf.post _).add (hg.post _)

theorem lift {J : Type*} [Finite J] {Y : J → C} {m : X → ∀ j, Mor A (Y j)}
    (h : ∀ j, Based V (fun x => m x j)) :
    Based V (fun x => bipro.lift (m x)) := by
  let := Fintype.ofFinite J
  exact sums (fun j => (h j).post (bipro.incl Y j))

end Based

end OAI.ArithmeticGeometry.Langlands.Script.Generic
