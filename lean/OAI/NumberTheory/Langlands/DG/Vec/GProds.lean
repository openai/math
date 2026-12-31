module

public import OAI.NumberTheory.Langlands.DG.Vec.ExtFF
public import OAI.NumberTheory.Langlands.DG.Vec.Prods
public import OAI.NumberTheory.Langlands.DG.Arity.Graded

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

open Arity DGCat

theorem gprods {I : Type} {X : I → vec.Obj} {n : I → ℤ} {p : ∀ i, vec.Ext Y (X i) (n i)}
    (b : ∀ m, Function.Bijective (fun y : Y.H m =>
      fun i => appH (p i) (show n i + m = n i + m by rfl) y)) :
    GProds p := by
  let s i := vec.shift (X i) (n i)
  rw [gprods_iff p s]
  let f m := LinearMap.pi (fun i => H m ((s i).target Y (p i)))
  have h (m) : Function.Bijective (f m) := by
    let e := Equiv.piCongrRight
      (fun i => (shiftH (s i) (show n i + m = n i + m by rfl)).toEquiv)
    rw [← e.bijective.of_comp_iff']
    convert b m using 1
    exact funext fun y => funext fun i => shiftH_target (s i) (p i) _ y
  exact prods_of (fun m => LinearEquiv.ofBijective (f m) (h m)) (fun _ _ _ => rfl)

end Vec
end OAI.NumberTheory.Langlands.DG
