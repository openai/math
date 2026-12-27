module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceAbs

/-!
# Triad acyclicity
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat

variable {I C : Type*} [LinearOrder I] [Category* C] [Preadditive C] [HasFiniteBiproducts C]
variable {J : Finset I}


/-- If lines are split short exact, the primal cube cochain is
absolutely exact in positive degrees. Indeed slicing in a direction
reduces to the primal cube of the kernel diagram on the remaining axes. -/
lemma primal_absolute (X : Triad J ⥤ C)
    (h : ∀ ⦃i a b c⦄ (l : Line i a b c),
      AbsSES (X.map (homOfLE l.fst)) (X.map (homOfLE l.snd)))
    (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain (primal_mono.functor ⋙ X)) n := by
  induction J using Finset.induction_on with
  | empty =>
    apply AbsoluteExactAt.of_isZero
    rw [IsZero.iff_id_eq_zero]
    apply Cell.π_ext
    intro s e
    change (s.val.card : ℤ) = n at e
    rw [Finset.subset_empty.mp s.property, Finset.card_empty] at e
    omega
  | @insert i K hi ih =>
    let S := CubeFr.Slice.of_insert hi
    let Y := (kernel_mono hi rfl).functor ⋙ X
    have k := ih Y (fun _ _ _ _ l => h (l.ker hi rfl))
    have line (s) : Line i (kernel hi rfl (primal s))
        (primal (S.bottom s)) (primal (S.top s)) := ⟨rfl,rfl,rfl,rfl⟩
    let u : primal_mono.functor ⋙ (kernel_mono hi rfl).functor ⟶
        S.bottom.monotone.functor ⋙ primal_mono.functor :=
      { app := fun s => homOfLE (line s).fst }
    exact (S.direction.absoluteExactAt_kernel_iff (X:=primal_mono.functor ⋙ X)
      (Functor.whiskerRight u X) (fun s => h (line s)) n).mp k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad
