module

public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.NCyl
import OAI.NumberTheory.BSD.Cat.Ultra.Exact

/-!
# Transporting cylinders in finite tensor products

Particularly for cut comparisons between pre/post arena objects.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link

open Obj

variable {ι κ : Type*} [Finite κ] {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor]
variable {P : Transport C D} [P.Exact] [P.Monoidal]
variable {X : κ → ∀ i, (C i).Obj} {x : κ → D.Obj}
variable {l : ∀ j, P.Link (X j) (x j)}

theorem rel_cutTensor {U : (j : κ) → (i : ι) → (X j i).Cut} {u : (j : κ) → (x j).Cut}
    (h : ∀ j, (l j).relCut (U j) (u j)) :
    (tensor l).relCut (fun i => Cut.tensor (fun j => U j i)) (Cut.tensor u) :=
  (rel_tensor (fun j => (l j).rel_incl (h j))).range

theorem rel_cyl (l : ∀ j, P.Link (X j) (x j)) (j : κ)
    {U : (i : ι) → (X j i).Cut} {u : (x j).Cut} (h : (l j).relCut U u) :
    (tensor l).relCut (fun i => cyl (fun a => X a i) j (U i)) (cyl x j u) := by
  classical
  simp only [cyl_def]
  refine rel_cutTensor (l:=l)
    (U:=fun a i => Function.update (fun k => (⊤ : (X k i).Cut)) j (U i) a)
    (u:=Function.update (fun _ => ⊤) j u) ?_
  intro a
  by_cases e : a = j
  · subst a; simpa only [Function.update_self]
  · simp only [Function.update_of_ne e]
    exact (l a).rel_top

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
