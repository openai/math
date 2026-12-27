module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathAlgebraImpl

/-!
# Algebra operations on path cords
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]


namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d e : ℕ) (x y z : X.Seat)

theorem path_rev :
    (X.path b d x y).Hom (X.path b d y x) (fun _ => rev) := by
  exact impl_path_rev X b d x y

theorem path_comp :
    (X.path b d x y).Pair (X.path b d y z) (X.path b d x z) (fun _ => comp) := by
  exact impl_path_comp X b d x y z

theorem path_duplicate :
    (X.path b (d+e) x y).Hom ((X.path b d x y).tensor (X.path b e x y))
      (fun _ => duplicate d e) := by
  exact impl_path_duplicate X b d e x y

theorem path_square :
    (X.path b d x x).Hom (X.path b d x x) (fun _ => TruncPath.square) := by
  apply (X.path_trunc b (d+d) x x (Nat.le_add_right d d)).of_surjective
    (fun _ => trunc_surjective _)
  exact ((X.path_comp b d x x x).lift.comp (X.path_duplicate b d d x x)).congr_apply
    fun _ p => (square_trunc p).symm

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
