module

public import OAI.NumberTheory.HeckeWeil.Prism.Bell.Batch
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Row operations on packets and their bells

Matrix action on output rows. At packet level this action
postcomposes the values with the matrix, and composes on
the nose; then it descends to bells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Prism

open T
open scoped Kronecker

variable {K R S U V : Type} [Field K]
variable {I : Type} [Fintype I] {X Y : I → Type}

namespace Feature

lemma left_left [Fintype R] [Fintype S]
    (F : Packet K R) (M : Matrix S R K) (N : Matrix U S K) :
    (F.left M).left N = F.left (N * M) :=
  congrArg (F.set ·) <| funext fun x => Matrix.mulVec_mulVec (F.val x) N M

lemma left_one [Fintype R] [DecidableEq R] (F : Packet K R) :
    F.left 1 = F :=
  congrArg (F.set ·) <| funext fun x => Matrix.one_mulVec (F.val x)

lemma left_shift [Fintype R] (F : Packet K R) (c) (M : Matrix S R K) :
    (F.shift c).left M = (F.left M).shift c := rfl

lemma left_mux [Fintype R] (F G : Packet K R) (t) (M : Matrix S R K) :
    (F.mux G t).left M = (F.left M).mux (G.left M) t :=
  congrArg ((F.mux G t).set ·) <| funext (by rintro (_ | _) <;> rfl)

lemma left_tensor [Fintype R] [Fintype U] (F : Packet K R) (G : Packet K U)
    (M : Matrix S R K) (N : Matrix V U K) :
    (F.tensor G).left (M ⊗ₖ N) = (F.left M).tensor (G.left N) := by
  dsimp [tensor, left, both, map, set]
  congr 1
  funext p j
  change (∑ i : R × U, M j.1 i.1 * N j.2 i.2 * (F.val p.1 i.1 * G.val p.2 i.2)) =
    (∑ i, M j.1 i * F.val p.1 i) * (∑ i, N j.2 i * G.val p.2 i)
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma left_tenPi [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ∀ i, Packet K (X i)) (M : ∀ i, Matrix (Y i) (X i) K) :
    (tenPi F).left (.of fun j k => ∏ i, M i (j i) (k i)) =
      tenPi (fun i => (F i).left (M i)) := by
  dsimp [tenPi, left, pi, map, set]
  congr 1
  funext p j
  change (∑ k : ∀ i, X i, (∏ i, M i (j i) (k i)) * ∏ i, (F i).val (p i) (k i)) =
    ∏ i, ∑ k, M i (j i) k * (F i).val (p i) k
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

end Feature

namespace Bell

variable {T : Tariff K} {P : Price Site T}

section Left

variable [Fintype R]

/-- Left action of a matrix on the bell. -/
def left (M : Matrix S R K) (x : Bell P (R → K)) : Bell P (S → K) :=
  through M.mulVecLin x

lemma bell_left (F : Packet K R) (M : Matrix S R K) :
    bell P (F.left M) = left M (bell P F) :=
  (through_bell M.mulVecLin F).symm

lemma left_mono (M : Matrix S R K) : Monotone (left (P := P) M) :=
  through_mono _

lemma left_left [Fintype S] (N : Matrix U S K) (M : Matrix S R K)
    (x : Bell P (R → K)) :
    left N (left M x) = left (N * M) x := by
  cases x; simp only [← bell_left, Feature.left_left]

lemma left_one [DecidableEq R] (x : Bell P (R → K)) : left 1 x = x := by
  cases x; simp only [← bell_left, Feature.left_one]

variable [Quiet T] [SaleAPI]

lemma left_cash (M : Matrix S R K) (x : Bell P (R → K)) (c) :
    left M (x * cash c) = left M x * cash c :=
  through_cash ..

lemma left_tensor [Fintype U] (M : Matrix S R K) (N : Matrix V U K)
    (x : Bell P (R → K)) (y : Bell P (U → K)) :
    left (M ⊗ₖ N) (tensor x y) = tensor (left M x) (left N y) := by
  cases x; cases y
  simp only [← bell_tensor, ← bell_left, Feature.left_tensor]

end Left

variable [Quiet T] [SaleAPI]

/-- Finite tensor product of bells. -/
def tenPi (x : ∀ i, Bell P (X i → K)) : Bell P ((∀ i, X i) → K) :=
  ∏ i, pull (fun z => z i) (x i)

lemma bell_tenPi (F : ∀ i, Packet K (X i)) :
    bell P (Feature.tenPi F) = tenPi (fun i => bell P (F i)) := by
  simp_rw [tenPi, ← bell_rows, ← Bell.bell_prod]
  exact Bell.eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun x => funext fun z => (Finset.prod_apply z Finset.univ
      (fun i y => (F i).val (x i) (y i))).symm)

lemma tenPi_mono : Monotone (tenPi (P := P) (X := X)) :=
  fun _ _ h => Finset.prod_le_prod fun i _ => pull_mono _ (h i)

lemma left_tenPi [DecidableEq I] [∀ i, Fintype (X i)]
    (M : ∀ i, Matrix (Y i) (X i) K) (x : ∀ i, Bell P (X i → K)) :
    left (.of fun j k => ∏ i, M i (j i) (k i)) (tenPi x) =
      tenPi (fun i => left (M i) (x i)) := by
  rw [show x = fun i => bell P (x i).rep from funext fun _ => (bell_rep _).symm]
  simp only [← bell_tenPi, ← bell_left, Feature.left_tenPi]

end Bell
end OAI.NumberTheory.HeckeWeil.Prism
