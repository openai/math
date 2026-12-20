module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Separated
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Units

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

/-- Left and right bit array. -/
abbrev Bits (I : Type*) := (I → Bool) × (I → Bool)

abbrev BitMat (I k : Type*) := Matrix (Bits I) (Bits I) k

section Ring
variable {I k : Type*} [Fintype I] [CommRing k]

def zip (π : Equiv.Perm I) (A : I → M₂ (M₂ k)) : BitMat I k :=
  Matrix.of fun x y => ∏ i, A i (x.2 (π i)) (y.2 (π i)) (x.1 i) (y.1 i)

theorem zip_apply (π : Equiv.Perm I) (A : I → M₂ (M₂ k)) (x y : Bits I) :
    zip π A x y = ∏ i, A i (x.2 (π i)) (y.2 (π i)) (x.1 i) (y.1 i) := rfl

lemma inLeft_apply (A : M₂ k) (i j x y : Bool) :
    inLeft A i j x y = if i = j then A x y else 0 := by
  cases i <;> cases j <;> rfl

lemma inRight_apply (A : M₂ k) (i j x y : Bool) :
    inRight A i j x y = if x = y then A i j else 0 := by
  cases x <;> cases y <;> rfl

lemma inLeft_one : inLeft (1 : M₂ k) = 1 := one_bmat.symm

lemma inLeft_mul (A B : M₂ k) : inLeft (A * B) = inLeft A * inLeft B := by
  simp [inLeft, bmat_mul]

lemma inRight_one : inRight (1 : M₂ k) = 1 := by
  ext i j x y
  by_cases h : i = j <;> simp [Matrix.one_apply, h, inRight_apply]

lemma inRight_mul (A B : M₂ k) : inRight (A * B) = inRight A * inRight B := by
  ext i j x y
  simp [Matrix.mul_apply, Matrix.sum_apply, inRight_apply]

variable [DecidableEq I]

theorem zip_mul (π : Equiv.Perm I) (A B : I → M₂ (M₂ k)) :
    zip π (fun i => A i * B i) = zip π A * zip π B := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [zip_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]
  exact (π.symm.arrowCongr (Equiv.refl Bool)).sum_comp _ |>.symm

def leftTensor (A : I → M₂ k) : BitMat I k :=
  Matrix.of fun x y => if x.2 = y.2 then ∏ i, A i (x.1 i) (y.1 i) else 0

def rightTensor (A : I → M₂ k) : BitMat I k :=
  Matrix.of fun x y => if x.1 = y.1 then ∏ i, A i (x.2 i) (y.2 i) else 0

section
omit [DecidableEq I]

theorem zip_left (π : Equiv.Perm I) (A : I → M₂ k) :
    zip π (fun i => inLeft (A i)) = leftTensor A := by
  ext x y
  simp [zip_apply, inLeft_apply, leftTensor, Finset.prod_ite_zero,
    show (∀ i, x.2 (π i) = y.2 (π i)) ↔ _ from
      (π.surjective.forall (p := fun i => x.2 i = y.2 i)).symm, funext_iff]

theorem zip_right (π : Equiv.Perm I) (A : I → M₂ k) :
    zip π (fun i => inRight (A (π i))) = rightTensor A := by
  ext x y
  simp [zip_apply, inRight_apply, rightTensor, Finset.prod_ite_zero, funext_iff,
    Equiv.prod_comp π (fun i => A i (x.2 i) (y.2 i))]

theorem leftTensor_one : leftTensor (fun _ : I => (1 : M₂ k)) = 1 := by
  ext x y
  simp [leftTensor, Matrix.one_apply, Finset.prod_ite_zero, ← funext_iff, Prod.ext_iff]
  split_ifs <;> simp_all

theorem zip_one (π : Equiv.Perm I) :
    zip π (fun _ => (1 : M₂ (M₂ k))) = 1 := by
  simp_rw [← inLeft_one, zip_left, leftTensor_one]

lemma parity_apply (a b x y : Bool) :
    (parity : M₂ (M₂ k)) a b x y =
    if a = b ∧ x = y then cond (x && a) (-1) 1 else 0 := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [parity, bmat]

theorem zip_parity (π : Equiv.Perm I) :
    zip π (fun _ => (parity : M₂ (M₂ k))) =
      Matrix.diagonal (fun x => ∏ i, cond (x.1 i && x.2 (π i)) (-1) 1) := by
  ext x y
  simp [zip_apply, parity_apply, Matrix.diagonal_apply, Finset.prod_ite_zero,
    forall_and, Prod.ext_iff,
    ← π.surjective.forall (p := fun i => x.2 i = y.2 i), funext_iff, and_comm]

end

theorem leftTensor_mul (A B : I → M₂ k) :
    leftTensor (fun i => A i * B i) = leftTensor A * leftTensor B := by
  simp_rw [← zip_left (Equiv.refl _), inLeft_mul, zip_mul]

def wireRaw (i : I) (X : M₂ k) : BitMat I k :=
  leftTensor (fun j => if j = i then X else 1)

private theorem wireRaw_apply (i : I) (X : M₂ k) (x y : Bits I) :
    wireRaw i X x y = if x.2 = y.2 ∧ (∀ j, j ≠ i → x.1 j = y.1 j)
      then X (x.1 i) (y.1 i) else 0 := by
  unfold wireRaw leftTensor
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i,
      (if j = i then X else 1 : M₂ k) (x.1 j) (y.1 j) =
      ∏ j ∈ Finset.univ.erase i, if x.1 j = y.1 j then (1 : k) else 0 := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.mem_erase.mp hj).1, Matrix.one_apply]
  rw [this]
  simp [Finset.prod_ite_zero, ← ite_and]

theorem wireRaw_one (i : I) : wireRaw i (1 : M₂ k) = 1 := by
  simp [wireRaw, leftTensor_one]

/-- Single left bit. -/
def wire (i : I) : M₂ k →ₐ[k] BitMat I k where
  toFun := wireRaw i
  map_one' := wireRaw_one i
  map_zero' := by ext; simp [wireRaw_apply]
  map_add' := by
    intro a b
    ext
    simp +contextual [wireRaw_apply, ite_add_ite]
  map_mul' a b := by
    unfold wireRaw
    rw [← leftTensor_mul]
    exact congrArg _ (funext fun j => by by_cases h : j = i <;> simp [h])
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← wireRaw_one i]
    ext
    simp [wireRaw_apply]

theorem wire_eq (i : I) (X : M₂ k) :
    wire i X = leftTensor (fun j => if j = i then X else 1) := rfl

theorem wire_commute {i j : I} (hij : i ≠ j) (X Y : M₂ k) :
    Commute (wire i X) (wire j Y) := by
  unfold Commute SemiconjBy
  simp only [wire_eq, ← leftTensor_mul]
  refine congrArg _ (funext fun k => ?_)
  by_cases h : k = i
  · simp [h, hij]
  · simp [h]

variable {Λ Ξ : Type*}

/-- Cost ≤ n: product of n copies of the matched parity gate with arbitrary
units *not depending on the lane* before, between, after. -/
inductive Cost (π : Λ → Equiv.Perm I) : ℕ → (Λ × Ξ → BitMat I k) → Prop where
| free (A : Ξ → BitMat I k) (hu : ∀ x, IsUnit (A x)) : Cost π 0 (fun w => A w.2)
| sign : Cost π 1 (fun w => zip (π w.1) (fun _ => parity))
| mul {m n A B} : Cost π m A → Cost π n B → Cost π (m+n) (A * B)

omit [DecidableEq I] in
lemma parity_sq : (parity : M₂ (M₂ k)) * parity = 1 := by
  simp [parity, bmat_mul, ← one_bmat]

lemma zip_parity_sq (π : Equiv.Perm I) :
    zip π (fun _ => (parity : M₂ (M₂ k))) * zip π (fun _ => parity) = 1 := by
  simp_rw [← zip_mul, parity_sq, zip_one]

lemma Cost.isUnit {π : Λ → Equiv.Perm I} {n} {A : Λ × Ξ → BitMat I k} (h : Cost π n A) :
    IsUnit A := by
  induction h with
  | free A hu => exact Pi.isUnit_iff.mpr fun w => hu w.2
  | sign =>
    exact Pi.isUnit_iff.mpr fun w =>
      isUnit_iff_exists.mpr ⟨_, zip_parity_sq _, zip_parity_sq _⟩
  | mul _ _ ha hb => exact ha.mul hb

private lemma leftTensor_unit (A : I → M₂ k) (h : ∀ i, IsUnit (A i)) :
    IsUnit (leftTensor A) :=
  (Pi.isUnit_iff.mpr h).map
    (show (I → M₂ k) →* BitMat I k from
      { toFun := leftTensor, map_mul' := leftTensor_mul, map_one' := leftTensor_one })

private lemma rightTensor_unit (A : I → M₂ k) (h : ∀ i, IsUnit (A i)) :
    IsUnit (rightTensor A) := by
  let f : (I → M₂ k) →* BitMat I k :=
    { toFun := rightTensor
      map_one' := by simp [← zip_right (Equiv.refl _), inRight_one, zip_one]
      map_mul' := fun A B => by simp [← zip_right (Equiv.refl _), inRight_mul, ← zip_mul] }
  exact (Pi.isUnit_iff.mpr h).map f

end Ring

variable {L R k : Type*} [Field k]

private theorem Generated.exists_cost {f : L → R → M₂ (M₂ k)} (h : Generated f) :
    ∃ n, ∀ {I Λ Ξ : Type} [Fintype I] [DecidableEq I]
        (π : Λ → Equiv.Perm I) (l : Ξ → I → L) (r : Ξ → I → R),
      Cost π n (fun w => zip (π w.1) (fun i => f (l w.2 i) (r w.2 (π w.1 i)))) := by
  induction h with
  | left a ha =>
    use 0
    intros
    simp_rw [zip_left]
    exact Cost.free _ fun _ => leftTensor_unit _ (fun _ => ha _)
  | right b hb =>
    use 0
    intro I Λ Ξ _ _ π l r
    convert Cost.free (fun x => rightTensor fun j => b (r x j))
      (fun _ => rightTensor_unit _ (fun _ => hb _)) using 1
    exact funext fun w => zip_right (π w.1) fun j => b (r w.2 j)
  | sign => exact ⟨1, by intros; exact Cost.sign⟩
  | mul _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m+n, ?_⟩
    intro I Λ Ξ _ _ π l r
    simp_rw [zip_mul]
    exact (hm π l r).mul (hn π l r)

theorem involution_cost [CharZero k] (T : L → R → M₂ k)
    (hs : ∀ i j, Separated fun l r => T l r i j)
    (hT : ∀ l r, T l r * T l r = 1) :
    ∃ n, ∀ {I Λ Ξ : Type} [Fintype I] [DecidableEq I]
        (π : Λ → Equiv.Perm I) (l : Ξ → I → L) (r : Ξ → I → R),
      Cost π n (fun w => leftTensor fun i => T (l w.2 i) (r w.2 (π w.1 i))) := by
  simpa only [switch_of_involution _ (hT ..), zip_left] using
    (Generated.switch_mem hs).exists_cost

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
