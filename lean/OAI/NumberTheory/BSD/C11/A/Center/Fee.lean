module

public import OAI.NumberTheory.BSD.C11.H.W.Pick
public import OAI.NumberTheory.BSD.C11.Script.Book
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Bridge cost formulas for grading Picks
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness
open scoped Matrix

namespace OAI.NumberTheory.BSD

open QHerm
open scoped Quaternion

namespace Biform

variable {ι κ : Type*} [Fintype κ]

/-- Pullback of quaternionic Euler along a rectangular matrix. -/
def rebase (e : Biform ι) (M : Matrix ι κ ℍ) : Biform κ :=
  let c : QHerm κ →ₗ[ℝ] QHerm ι :=
    { toFun := fun A => A.cong M
      map_add' := fun _ _ => cong_add ..
      map_smul' := fun _ _ => cong_smul .. }
  e.compl₁₂ c c

lemma rebase_apply (e : Biform ι) (M : Matrix ι κ ℍ) (A B) :
    e.rebase M A B = e (A.cong M) (B.cong M) := rfl

lemma rebase_rankOne (e : Biform ι) (M : Matrix ι κ ℍ) (x y : QCol κ) :
    e.rebase M (rankOne x) (rankOne y) = e (rankOne (M * x)) (rankOne (M * y)) := by
  rw [rebase_apply, cong_rankOne, cong_rankOne]

end Biform

namespace C11.Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type}
variable (P : Pick C ℓ)

/-- Initial Bridge cost (Euler on the diagonal), for horizontal realizations
at a probe in the initial word-chart over a Pick. -/
def initialFee (w : Word P.X (Fin 2)) (s : Sheet w.obj) (x : QCol w.axis) : ℝ :=
  P.S.fee (w.rebase P.ι) s (w.up P.m * x)

/-- Change in the Bridge cost in grading and centering.
Formula independent of choice of left word, left sheet, Book and realization:
only needs the shape. -/
def feeChange (β : ℝ) (w : Shape (Fin 2)) (x : QCol w.axis) : ℝ :=
  (1 - β) * ∑ j : w.idx → P.L, (∏ i, P.p (j i)) *
    (let u := (w.shifts (fun l => (P.mean l).cong P.mᴴ) j).eval x
     let v := (w.shifts P.shift j).eval x
     ((u - v)^2 - u^2))

/-- The new Bridge cost on graded word-charts. -/
def lightFee (β : ℝ) (w : Word P.Y (Fin 2)) (s : Sheet w.obj) (x : QCol w.axis) : ℝ :=
  (Nat.card s.idx : ℝ) *
    ((∑ i, P.S.c (.one ..) (P.m * w.localize x i)) + P.feeChange β w x)

/-- Initial (unshifted) Euler on any word shape and number of copies. -/
def euler (w : Shape (Fin 2)) (k : ℕ) : Biform w.axis :=
  (k : ℝ) • Biform.blocks w.coord fun _ => (P.S.e (.one ..)).rebase P.m

lemma euler_rankOne (w : Shape (Fin 2)) (k : ℕ) (x y : QCol w.axis) :
    P.euler w k (rankOne x) (rankOne y) =
      k * ∑ i, P.S.e (.one ..) (rankOne (P.m * w.localize x i))
        (rankOne (P.m * w.localize y i)) := by
  rw [euler, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    Biform.blocks_apply]
  exact congrArg ((k : ℝ) * ·) (Finset.sum_congr rfl fun i _ =>
    (P.S.e (.one ..)).rebase_rankOne P.m (w.localize x i) (w.localize y i))

lemma lightFee_eq (β : ℝ) (w : Word P.Y (Fin 2)) (s : Sheet w.obj) (x : QCol w.axis) :
    P.lightFee β w s x = P.euler w (Nat.card s.idx) (rankOne x) (rankOne x)
      + Nat.card s.idx * P.feeChange β w x := by
  rw [lightFee, mul_add, euler_rankOne]; rfl

end C11.Pick
end OAI.NumberTheory.BSD
