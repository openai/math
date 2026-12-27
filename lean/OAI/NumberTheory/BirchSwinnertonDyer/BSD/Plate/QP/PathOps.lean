module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace

/-!
# Basic operations on path cords
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]

namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)

theorem path_aug : (X.path b d x y).Hom (Cord.unit _) (fun _ => aug) := by
  exact impl_path_aug X b d x y

theorem path_one : (X.path b d x x).Fixed (fun _ => (1 : X.tPath _ _ _ _)) := by
  exact impl_path_one X b d x

theorem path_hasMH (v : V) : ∃ H, (X.path b d x y).MH v H := by
  exact impl_path_hasMH X b d x y v

theorem pathQ_honest (X : QP ℚ) [X.Linked] (d : ℕ) (x y : X.Seat) :
    (X.pathQ d x y).Honest := by
  exact impl_pathQ_honest X d x y

theorem Hom.path {X Y : QP k} [X.Linked] [Y.Linked] (f : X ⟶ Y)
    (b : V → k →+* Qbar) (d : ℕ) {x y : X.Seat} {x' y' : Y.Seat}
    (hx : x ≫ f = x') (hy : y ≫ f = y') :
    (X.path b d x y).Hom (Y.path b d x' y')
      (fun v => mapTo (f.pt (arch (b v))).hom (f.tip_eq hx _) (f.tip_eq hy _)) := by
  exact Hom.impl_path f b d hx hy

theorem path_trunc {m : ℕ} (h : m ≤ d) :
    (X.path b d x y).Hom (X.path b m x y) (fun _ => trunc h) := by
  exact impl_path_trunc X b d x y h

theorem path_along {l W : Type} [Field l] (i : k →+* l)
    (b : V → l →+* Qbar) (c : W → k →+* Qbar)
    (j : V → W) (h : ∀ v, (b v).comp i = c (j v))
    (d : ℕ) (x y : X.Seat) :
    ((X.bc i).path b d (x.bc i) (y.bc i)).Over
      ((X.path c d x y).restrict (Mesh.along b c i j h))
      (fun v => X.pathSeam i (h v) d x y) := by
  exact impl_path_along X i b c j h d x y

theorem path_length (n : ℕ) :
    (X.path b d x y).Stable (fun _ => length n) := by
  cases n with
  | zero => exact Cord.stable_top _
  | succ n =>
    by_cases h : n ≤ d
    · simpa only [length, _root_.dite_eq_left h] using (X.path_trunc b d x y h).ker
    · simpa only [length, _root_.dite_eq_right h] using (X.path b d x y).stable_bot

theorem path_toQ (X : QP ℚ) [X.Linked] (i : ℚ →+* k)
    (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat) :
    ((X.bc i).path b d (x.bc i) (y.bc i)).Over ((X.pathQ d x y).restrict (toQ b))
      (fun v => X.pathSeam i (a := b v) (b := placeQ ()) (Subsingleton.elim _ _) d x y) :=
  X.path_along i b placeQ (fun _ => ()) (fun _ => Subsingleton.elim _ _) d x y

section
variable {X Y : QP k} (e : X ≅ Y) {x y : X.Seat} {x' y' : Y.Seat}
    (hx : x ≫ e.hom = x') (hy : y ≫ e.hom = y')

@[instance_reducible] def tPathEquiv (d : ℕ) (c : k →+* ℂ) :
    X.tPath c d x y ≃ₗ[ℚ] Y.tPath c d x' y' :=
  mapEquiv (TopCat.homeoOfIso ((ptFunctor c).mapIso e))
    (e.hom.tip_eq hx c) (e.hom.tip_eq hy c)

lemma path_iso [X.Linked] [Y.Linked] (b : V → k →+* Qbar) (d : ℕ) :
    (X.path b d x y).Over (Y.path b d x' y') (fun v => tPathEquiv e hx hy d (arch (b v))) :=
  e.hom.path b d hx hy

end

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
