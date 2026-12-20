module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Enlarge
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Ride

/-!
# The middle insertion arrow (for enlargement)

Move an external factor to the middle of the host.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet
open Arr Ob
variable [C.Tensor]

namespace Ob
variable (A B X : C.Ob)

/-- Move the first factor A past B. -/
def middle : C.Arr := A.swap B * X.id

@[wt] theorem src_middle : (A.middle B X).src = A * (B * X) := by unfold middle; wt

@[wt] theorem tgt_middle : (A.middle B X).tgt = B * A * X := by unfold middle; wt

@[wt] theorem iso_middle : (A.middle B X).Iso := by unfold middle; wt

variable {X}

theorem middle_nat {f} (hf : f :ₒ X ⟶ X) :
    (B*A).id * f ⊚ A.middle B X = A.middle B X ⊚ A.id * (B.id * f) := by
  rwₒ [middle, ← mul_assoc, ← id_mul, ← comp_mul_comp, ← comp_mul_comp,
    id_comp, id_comp, comp_id, comp_id]

variable {B} [C.Rectangle]

theorem map_middle {U V} (hu : U ≤ B.full) (hv : V ≤ X.full) :
    (A.middle B X).map (A.full * (U * V)) = U * A.full * V := by
  rwₒ [middle, ← mul_assoc, map_mul_id, map_swap_mul]

theorem map_middle_full (B) {V} (hv : V ≤ X.full) :
    (A.middle B X).map (A.full * (B.full * V)) = (B*A).full * V := by
  rw [map_middle A le_rfl hv, full_mul]

end Ob

variable {Λ : Type} [Finite Λ]

theorem Stack.ride_middle (X : C.Stack Λ) (A : C.Ob) {B} {f : Λ → C.Arr}
    (hf : ∀ s, f s :ₒ B ⟶ B) :
    X.ride (B*A) (B*A) (fun s => f s * A.id) ⊚ A.middle B X.total =
      A.middle B X.total ⊚ A.id * X.ride B B f := by
  have h : A.swap B :ₒ A * B ⟶ B * A := by wt
  have hi : A.id :ₒ A ⟶ A := by wt
  rw [middle, ← X.ride_const h, X.mul_ride hf hi,
    ← X.ride_comp (fun _ => h) (by intro; wt), ← X.ride_comp (by intro; wt) (fun _ => h)]
  exact congrArg (X.ride _ _) (funext fun s => (swap_nat_on hi (hf s)).symm)

theorem Weave.Good.action_amp [Fintype J] {V W : C.Weave (J × Bool)}
    (hv : V.Good) (hw : W.Good) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
    {x y} (hx : V.PairOn V x) (hy : (V*W).PairOn (V*W) y)
    (he : ∀ i j, y i j ⊚ V.pack.link W.pack i j =
      V.pack.link W.pack i j ⊚ x i j * (W.pack.obj i j).id) :
    (V*W).action (V*W) X π y ⊚ (W.obj univ).middle (V.obj univ) X.total =
      (W.obj univ).middle (V.obj univ) X.total ⊚ (W.obj univ).id * V.action V X π x := by
  simp_rw [Weave.action, hv.pairZip_amp hw hx hy he]
  exact X.ride_middle _ (fun _ => hv.pairZip_on hv ..)

end Sheet
end OAI.NumberTheory.BSD.RADCOM
