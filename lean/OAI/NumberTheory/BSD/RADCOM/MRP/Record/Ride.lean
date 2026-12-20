module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Eigen
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor

/-!
# Matching action sectorwise

Each sector has its own permutation; the pair arrows act accordingly
on the side object within this sector.

The general construction, `X.ride`, takes one arrow per sector and
acts on the side object, doing nothing else.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace Sheet
open Arr Ob
variable [C.Tensor] {Λ : Type} [Finite Λ]

namespace Stack
variable (X : C.Stack Λ)

/-- Transform a side object by a sector-dependent arrow. -/
def ride (A B : C.Ob) (f : Λ → C.Arr) : C.Arr :=
  (X.tensorLeft A).diag (X.tensorLeft B) fun i => f i * (X.part i).id

theorem ride_on (A B : C.Ob) (f : Λ → C.Arr) :
    X.ride A B f :ₒ A * X.total ⟶ B * X.total := diag_on ..

@[wt] theorem src_ride (A B : C.Ob) (f : Λ → C.Arr) :
    (X.ride A B f).src = A * X.total := rfl

@[wt] theorem tgt_ride (A B : C.Ob) (f : Λ → C.Arr) :
    (X.ride A B f).tgt = B * X.total := rfl

variable {A B D : C.Ob} {f g : Λ → C.Arr}

theorem ride_const {a : C.Arr} (ha : a :ₒ A ⟶ B) :
    X.ride A B (fun _ => a) = a * X.total.id := by
  rw [ride, tensorLeft_diag _ _ (by intro; wt) ha, diag_id]

theorem ride_id (A : C.Ob) : X.ride A A (fun _ => A.id) = (A * X.total).id := by
  rw [ride_const _ (by wt), id_mul]

theorem ride_zero (A B : C.Ob) :
    X.ride A B (fun _ => A.zero B) = (A * X.total).zero (B * X.total) := by
  rw [ride_const _ (by wt), zero_mul_arr, src_id, tgt_id]

theorem ride_comp (hf : ∀ i, f i :ₒ A ⟶ B) (hg : ∀ i, g i :ₒ B ⟶ D) :
    X.ride A D (fun i => g i ⊚ f i) = X.ride B D g ⊚ X.ride A B f := by
  rw [ride, ride, ride, diag_comp_diag _ _ _ (by intro; wt)]
  congr 1
  funext i
  rwₒ [← comp_mul_id]

theorem ride_iso (hf : ∀ i, f i :ₒ A ⟶ B) (hi : ∀ i, (f i).Iso) :
    (X.ride A B f).Iso := by
  rw [ride, iso_diag_iff _ _ (by intro; wt)]
  intro; wt

theorem mul_ride (hf : ∀ i, f i :ₒ A ⟶ B)
    {Y Z : C.Ob} {a} (ha : a :ₒ Y ⟶ Z) :
    a * X.ride A B f = X.ride (Y*A) (Z*B) (fun i => a * f i) := by
  simp only [ride, tensorLeft_mul, mul_assoc]
  exact (tensorLeft_diag _ _ (by intro; wt) ha).symm

/-- If all external cuts have a common eigen-sign, so does their direct
sum (after including the full sector factors). -/
theorem ride_eigenSign [C.Rectangle] [C.Reg] (hf : ∀ i, f i :ₒ A ⟶ A)
    {U : Λ → C.Cut} (hu : ∀ i, U i ≤ A.full)
    {b : ZMod 2} (he : ∀ i, (f i).EigenSign (U i) b) :
    (X.ride A A f).EigenSign
      ((X.tensorLeft A).box fun i => U i * (X.part i).full) b := by
  intro x hx
  obtain ⟨hx,h⟩ := (X.tensorLeft A).mem_box.mp hx
  refine (X.tensorLeft A).el_ext (by wt) (by split; exact hx; exact Cut.neg_mem _ hx) (fun i => ?_)
  have k := (he i).mul (eigenSign_id le_rfl) (hf i)
    (Y := X.part i) (by wt) (hu i) le_rfl _ (h i)
  rw [add_zero] at k
  rw [ride, pr_diag_apply _ _ (by intro; wt), k]
  split <;> simp

end Stack

namespace Weave
variable [Fintype J]

def action (V W : C.Weave (J × Bool)) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
    (x : J → J → C.Arr) : C.Arr :=
  X.ride (V.obj univ) (W.obj univ) fun i => V.pairZip W (π i) x

variable {V W T : C.Weave (J × Bool)} (hv : V.Good) (hw : W.Good) (ht : T.Good)
variable (X : C.Stack Λ) (π : Λ → Equiv.Perm J)

theorem action_on (x) :
    V.action W X π x :ₒ V.obj univ * X.total ⟶ W.obj univ * X.total := X.ride_on ..

@[wt] theorem src_action (x) : (V.action W X π x).src = V.obj univ * X.total := rfl
@[wt] theorem tgt_action (x) : (V.action W X π x).tgt = W.obj univ * X.total := rfl

namespace Good
variable {x y : J → J → C.Arr}
include hv

theorem action_id :
    V.action V X π (fun i j => (V.pack.obj i j).id) = (V.obj univ * X.total).id := by
  simp_rw [action, hv.pairZip_id, X.ride_id]

include hw

theorem action_iso (hx : V.PairOn W x) (hi : ∀ i j, (x i j).Iso) :
    (V.action W X π x).Iso :=
  X.ride_iso (fun _ => hv.pairZip_on hw ..) (fun _ => hv.pairZip_iso hw hx hi _)

theorem action_local {f : J × Bool → C.Arr} (hf : ∀ s, f s :ₒ V.obj {s} ⟶ W.obj {s}) :
    V.action W X π (fun i j => f (i,false) * f (j,true)) = V.zip W f univ * X.total.id := by
  simp_rw [action, fun σ => hv.pairZip_local hw σ hf, X.ride_const (hv.zip_on hw f univ)]

theorem action_zero (hx : V.PairOn W x)
    {i} (hz : ∀ j, x i j = (V.pack.obj i j).zero (W.pack.obj i j)) :
    V.action W X π x = (V.obj univ * X.total).zero (W.obj univ * X.total) := by
  simp_rw [action, fun σ => hv.pairZip_zero (π := σ) hw hx (hz _), X.ride_zero]

include ht

theorem action_comp (hx : V.PairOn W x) (hy : W.PairOn T y) :
    V.action T X π (fun i j => y i j ⊚ x i j) = W.action T X π y ⊚ V.action W X π x := by
  simp_rw [action, hv.pairZip_comp hw ht hx hy]
  exact X.ride_comp (fun _ => hv.pairZip_on hw ..) (fun _ => hw.pairZip_on ht ..)

end Good
end Weave
end Sheet
end OAI.NumberTheory.BSD.RADCOM
