module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorPull

/-!
# Reading drawer points in the raw system
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped Ac
open Patchwork Film

namespace Floor

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D]
variable {C : Ac.{0}} [Tensor C] [Rows C] {r : Epoch p N}
variable {L : LabelCat C (Shelf D)} [L.Law]
variable (R : LabelCat C Floor) [R.Law] {w : Stand L r}
variable (law : w.film.Lawful) (res : w.film.Results)
    (ok : (hall R w).film.Lawful) (results : (hall R w).film.Results)
    (k : (hall R w).film.price.Recovery)
variable {A : Row L.cat}

lemma of_admissible {x : w.film.Strip A} (h : (pitfall R x).Admissible) :
    x.Admissible where
  good := h.good
  partner := fun _ hj => by rw [← val_id R]; exact h.partner hj
  lower hj := (val_id R x (w.film.origin A) _).symm.trans_lt (h.lower hj)
  upper hj := (val_id R (w.film.origin A) x _).symm.trans_lt (h.upper hj)

include results in
lemma lower_frame (x : w.film.Strip A) :
    lower R res (w.frame x) = (hall R w).frame (pitfall R x) := by
  unfold Stand.frame
  by_cases h : x.Uses
  · have g := admissible R (res.admissible ⟨x,h⟩)
    rw [dite_eq_left h, dite_eq_left (.mk g)]
    rfl
  · have g : ¬ (pitfall R x).Uses :=
      fun a => h (.mk (of_admissible R (results.admissible ⟨_,a⟩)))
    rw [dite_eq_right h, dite_eq_right g]
    rfl

lemma point (x : r.Clip A.lLab.flat) :
    w.point (pull R law res ok results k) A x =
      (hall R w).point k ((take L R).row A) x :=
  congrArg k.map (lower_frame R res results (w.slate A x))

lemma mark (S : Shelf D) (x : r.Clip S.flat) :
    w.mark (pull R law res ok results k) S x = (hall R w).mark k (lot S) x :=
  point R law res ok results k (A := L.sensorRow S) x

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
