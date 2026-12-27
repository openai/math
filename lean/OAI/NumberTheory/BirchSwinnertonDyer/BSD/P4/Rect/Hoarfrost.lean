module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Frozen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tent.Frost

/-!
# Strong price of frozen rectangle operations

`hard C` is the pullback of `W.tameΛ.strong`. Its `GoodMap` condition
is definitionally that on mapping to Λ. Thus estimates in this file
are ready for the Λ layers. Using `hard` allows using the TameSys laws
directly on AQ composites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


variable {C : Context} {ι : Type} {u : ι → ℝ}

theorem payΛ_obj {Z : ι → QA C} (h : (hard C).GoodObj u Z) :
    C.R.W.tameΛ.strong.GoodObj u (fun i ↦ (payΛ C).obj (Z i)) := h
theorem payΛ_map {Z T : ι → QA C} {f : ∀ i, Z i ⟶ T i} (h : (hard C).GoodMap u f) :
    C.R.W.tameΛ.strong.GoodMap u (fun i ↦ (payΛ C).map (f i)) := h

namespace Backdrop.Frozen

variable {D E : ι → Backdrop C}
variable {A B : ι → Plate}
variable (d : Frozen u D) (Y : Primary)
include d

/-- Integral price of the underlying cell objects. -/
theorem cellZ (a : Plate.Frozen C u A) :
    C.R.W.tameA.GoodObj u (fun i ↦ (D i).cellZ Y (A i)) := by
  exact (Tent.reference d Y a).1

theorem cell (a : Plate.Frozen C u A) :
    (hard C).GoodObj u (fun i ↦ (D i).cell Y (A i)) :=
  (paysHard C).obj (d.cellZ Y a)


theorem act (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (le : ∀ i, A i ≤ B i) :
    (hard C).GoodMap u (fun i ↦ (D i).act Y (le i)) := by
  exact Tent.act_price d Y a b le

theorem lift_act (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (le : ∀ i, A i ≤ B i) (paid : ∀ i, (D i).PaidFresh Y.height (A i) (B i)) :
    ∃ f : ∀ i, (D i).cell Y (B i) ⟶ (D i).cell Y (A i),
      (hard C).GoodMap u f ∧ ∀ i, f i ≫ (D i).act Y (le i) = 𝟙 _ := by
  exact (Tent.act_funded d Y a b le paid).split

theorem rise (e : Frozen u E) (a : Plate.Frozen C u A) (le : ∀ i, D i ≤ E i)
    (same : ∀ i, (D i).SameOff (E i) (A i).face) :
    (hard C).GoodMap u (fun i ↦ Backdrop.rise (le i) Y (.cell (A i))) := by
  exact (Tent.rise_paid d Y e a le same).hom

theorem rise_inv (e : Frozen u E) (a : Plate.Frozen C u A) (le : ∀ i, D i ≤ E i)
    (same : ∀ i, (D i).SameOff (E i) (A i).face) :
    (hard C).GoodMap u (fun i ↦ (riseIso (le i) Y (.cell (A i)) (same i)).inv) := by
  exact (Tent.rise_paid d Y e a le same).inv


theorem showCell (a : Plate.Frozen C u A) (x : ι → ℝ)
    (t : ∀ i, Thick Y.height (Aster.single (x i)) (A i)) :
    (hard C).GoodMap u (fun i ↦ (D i).showCell Y (t i)) := by
  exact (Tent.crossing d Y a x (fun i ↦ (t i).face.symm)).1

theorem skim (a : Plate.Frozen C u A) (x : ι → ℝ)
    (t : ∀ i, Gen (Aster.single (x i)) (A i)) :
    (hard C).GoodMap u (fun i ↦ (D i).skim Y (t i)) := by
  exact (Tent.crossing d Y a x (fun i ↦ (t i).face.symm)).2

end Backdrop.Frozen
open Backdrop

namespace Seat.Frozen

variable {a b : ι → Seat}
variable (f : Seat.Frozen C u a)
include f

theorem trussZ (P : Pool C) (Y : Primary) :
    C.R.W.tameA.GoodObj u (fun i ↦ (nominal C).seatZ Y (P.J Y) (a i)) := by
  exact Tent.seat_objects Y f P

theorem seat (P : Pool C) (Y : Primary) :
    (hard C).GoodObj u (fun i ↦ (nominal C).seat Y (P.J Y) (a i)) :=
  (paysHard C).obj (f.trussZ P Y)

theorem up (g : Seat.Frozen C u b) (P : Pool C) (Y : Primary)
    (le : ∀ i, a i ≤ b i) (ok : ∀ i, (nominal C).Aloft P (b i)) :
    (hard C).GoodMap u (fun i ↦ (truss P Y).up (le i)) := by
  exact Tent.up Y P f g le ok


theorem undo (P Q : Pool C) (Y : Primary) {x : ι → ℝ} {I : ι → Slab}
    (fin : (Set.range I).Finite) (d : ∀ i, Drop (x i) (I i) (b i) (a i))
    (ok : ∀ i, (nominal C).Span P Q (x i) (I i) (a i)) :
    (hard C).GoodMap u (fun i ↦ (truss P Y).undo Q (x i) (I i) (b i) (a i)) := by
  exact Tent.undo Y P Q f fin d ok

end Seat.Frozen

theorem Plate.Frozen.point {A} (a : Plate.Frozen C u A) (P : Pool C) (Y : Primary)
    (ok : ∀ i, (nominal C).Aloft P (.placed (A i))) :
    (hard C).GoodMap u (fun i ↦ (truss P Y).point (A i)) :=
  (Seat.Frozen.blank C u).up a.seat P Y (fun _ ↦ Seat.blank_le _) ok

theorem ignite_good (u : ι → ℝ) (P : Pool C) (Y : Primary) {x : ι → ℝ} {I : ι → Slab}
    (fin : (Set.range I).Finite)
    (ok : ∀ i, (nominal C).Aloft P (.placed (.single (x i) (I i)))) :
    (hard C).GoodMap u (fun i ↦ ignite P Y (x i) (I i)) := by
  have a := Plate.Frozen.single u (x := x) (fun i ↦
    (ok i).here (Finset.mem_singleton_self (x i))) fin
  exact ((a.point P Y ok).comp
    ((Backdrop.Frozen.nominal u C).skim Y a x (fun i ↦ gen_single ..))).congr
      (fun i ↦ point_skim Y _ _ (ok i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
