module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Inv
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width

/-!
# Graded inverses
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ C S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
variable {K : C → S} {c : ι → C} {d : κ → C}

namespace QMat
variable {A : QMat ι κ}

theorem Graded.pinv (h : A.Graded K c d) : A.pinv.Graded K d c :=
  have hp : ElimClosed (fun A => A.Graded K) :=
    { zero := fun _ _ => Graded.zero
      add := Graded.add
      sub := Graded.sub
      mul := Graded.mul
      adj := Graded.adj
      basisRow := fun _ i => Graded.unitRow i
      inv := fun h => ⟨by rintro ⟨⟩ ⟨⟩ _; rfl, fun i j => inv_mem (h.mem i j)⟩ }
  hp.pinv h

theorem Graded.rowProj (h : A.Graded K c d) : A.rowProj.Graded K d d :=
  h.pinv.mul h

theorem Graded.colProj (h : A.Graded K c d) : A.colProj.Graded K c c :=
  h.mul h.pinv

theorem Graded.inv [Finite ι] {B : QMat ι ι} {e : ι → C} (h : B.Graded K c e) :
    B⁻¹.Graded K e c := by
  by_cases hu : IsUnit B
  · rw [← pinv_eq_inv hu]; exact h.pinv
  rw [inv_eq_zero_of_not_isUnit hu]; exact Graded.zero

end QMat

namespace HMat
variable [Finite ι] {A : HMat ι} {B : QMat ι κ} {D : HMat κ}

theorem Graded.inv (h : A.Graded K c) : A⁻¹.Graded K c :=
  h.mat.inv

theorem Graded.schur (ha : A.Graded K c) (hb : B.Graded K c d) (hd : D.Graded K d) :
    (A.schur B D).Graded K d :=
  hd.sub (ha.inv.pull hb)

end HMat
end OAI.NumberTheory.BSD.RADCOM
