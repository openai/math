module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Nonnegatively graded cohomology modules

Interface to the diagonal argument for PD. We work with Type-1 graded modules.
To avoid transports, we use witness arguments `e : i + j = k` throughout. The
Künneth isomorphism condition is `GMod.Kunneth`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open scoped TensorProduct

structure GMod (K : Type) [CommRing K] where
  V : ℕ → Type 1
  [add : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module K (V i)]

attribute [instance] GMod.add GMod.module

namespace GMod

variable {K : Type} [CommRing K]

instance : CoeFun (GMod K) (fun _ => ℕ → Type 1) := ⟨V⟩

variable (A B C : GMod K)

abbrev Bilin : Type 1 :=
  ∀ ⦃k i j : ℕ⦄, i + j = k → A i →ₗ[K] B j →ₗ[K] C k

@[ext]
structure Split (n : ℕ) where
  i : ℕ
  j : ℕ
  eq : i + j = n
  deriving DecidableEq

namespace Split

variable {n : ℕ}

lemma i_inj : Function.Injective (i (n := n)) := by
  rintro ⟨_, _, rfl⟩ ⟨_, _, e⟩ h
  cases h
  exact Split.ext rfl (Nat.add_left_cancel e).symm

def equivFin : Split n ≃ Fin (n + 1) where
  toFun s := ⟨s.i, by have := s.eq; omega⟩
  invFun i := ⟨i, n - i, by omega⟩
  left_inv _ := i_inj rfl
  right_inv _ := rfl

instance : Fintype (Split n) := .ofEquiv _ equivFin.symm

end Split

variable {i j n : ℕ}

def tmul (e : i + j = n) : A i →ₗ[K] B j →ₗ[K] (∀ s : Split n, A s.i ⊗[K] B s.j) :=
  (TensorProduct.mk _ _ _).compr₂
    (LinearMap.single K (fun s : Split n => A s.i ⊗[K] B s.j) ⟨i, j, e⟩)

variable {A B C}

def lift {D : Type*} [AddCommMonoid D] [Module K D]
    (f : ∀ ⦃i j⦄, i + j = n → A i →ₗ[K] B j →ₗ[K] D) :
    (∀ s : Split n, A s.i ⊗[K] B s.j) →ₗ[K] D :=
  LinearMap.lsum K _ K (fun s : Split n => TensorProduct.lift (f s.eq))

@[simp]
lemma lift_tmul {D : Type*} [AddCommMonoid D] [Module K D]
    (f : ∀ ⦃i j⦄, i + j = n → A i →ₗ[K] B j →ₗ[K] D)
    (e : i + j = n) (x : A i) (y : B j) :
    lift (A := A) (B := B) f (tmul A B e x y) = f e x y := by
  simp only [lift, tmul, LinearMap.compr₂_apply, LinearMap.single_apply,
    LinearMap.lsum_piSingle, TensorProduct.mk_apply, TensorProduct.lift.tmul]

@[elab_as_elim]
lemma tensor_induction {motive : (∀ s : Split n, A s.i ⊗[K] B s.j) → Prop}
    (zero : motive 0)
    (tmul : ∀ {i j} (e : i + j = n) (x : A i) (y : B j), motive (tmul A B e x y))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (w : (∀ s : Split n, A s.i ⊗[K] B s.j)) : motive w := by
  refine Pi.single_induction motive w zero add ?_
  intro s t
  induction t with
  | add _ _ h h' => rw [Pi.single_add]; exact add _ _ h h'
  | tmul x y => exact tmul s.eq x y

def Kunneth (f : Bilin A B C) : Prop :=
  ∀ n, Function.Bijective (lift (n := n) (A := A) (B := B) (@f n))

namespace Kunneth

variable {f : Bilin A B C} (h : Kunneth f)

def equiv (n : ℕ) : (∀ s : Split n, A s.i ⊗[K] B s.j) ≃ₗ[K] C n :=
  .ofBijective (lift (@f n)) (h n)

@[simp]
lemma equiv_tmul (e : i + j = n) (x : A i) (y : B j) :
    h.equiv n (tmul A B e x y) = f e x y :=
  lift_tmul (@f n) e x y

include h in
@[elab_as_elim]
lemma induction {motive : C n → Prop}
    (zero : motive 0)
    (pure : ∀ {i j} (e : i + j = n) (x : A i) (y : B j), motive (f e x y))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (w : C n) : motive w := by
  obtain ⟨t, rfl⟩ := (h.equiv n).surjective w
  induction t using tensor_induction with
  | zero => simpa
  | tmul e x y => simpa using pure e x y
  | add _ _ a b => simpa using add _ _ a b

variable {D : Type*} [AddCommMonoid D] [Module K D]

def desc (g : ∀ ⦃i j⦄, i + j = n → A i →ₗ[K] B j →ₗ[K] D) : C n →ₗ[K] D :=
  (lift g).comp (h.equiv n).symm.toLinearMap

@[simp]
lemma desc_apply (g : ∀ ⦃i j⦄, i + j = n → A i →ₗ[K] B j →ₗ[K] D)
    (e : i + j = n) (x : A i) (y : B j) :
    h.desc g (f e x y) = g e x y := by
  rw [← h.equiv_tmul]
  simp [desc, -equiv_tmul]

end Kunneth
end GMod

/-- Graded-commutative unital algebra. -/
structure GAlg (K : Type) [CommRing K] extends GMod K where
  one : V 0
  cup : toGMod.Bilin toGMod toGMod
  one_cup {i : ℕ} (e : 0 + i = i) (x : V i) : cup e one x = x
  cup_one {i : ℕ} (e : i + 0 = i) (x : V i) : cup e x one = x
  cup_assoc {i j k a b c : ℕ} (e₁ : i + j = a) (e₂ : a + k = c) (e₃ : j + k = b)
    (x : V i) (y : V j) (z : V k) :
    cup e₂ (cup e₁ x y) z = cup (by omega) x (cup e₃ y z)
  cup_comm {i j k : ℕ} (e : i + j = k) (x : V i) (y : V j) :
    cup e x y = (-1 : ℤ)^(i * j) • cup (by omega) y x

namespace GAlg

attribute [simp] one_cup cup_one

variable {K : Type} [CommRing K]

instance : CoeFun (GAlg K) (fun _ => ℕ → Type 1) := ⟨fun A => A.V⟩

variable (A B C : GAlg K)

@[ext]
structure Hom where
  f (i : ℕ) : A i →ₗ[K] B i
  map_one : f 0 A.one = B.one
  map_cup {i j k : ℕ} (e : i + j = k) (x : A i) (y : A j) :
    f _ (A.cup e x y) = B.cup e (f _ x) (f _ y)

attribute [simp] Hom.map_one Hom.map_cup

variable {A B C}

instance : CoeFun (A.Hom B) (fun _ => ∀ i, A i →ₗ[K] B i) := ⟨Hom.f⟩

@[simps]
def id (A : GAlg K) : A.Hom A where
  f _ := .id
  map_one := rfl
  map_cup _ _ _ := rfl

@[simps]
def Hom.comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  f i := (g i).comp (f i)
  map_one := by simp
  map_cup := by simp

def cross (f : A.Hom C) (g : B.Hom C) :
    GMod.Bilin A.toGMod B.toGMod C.toGMod :=
  fun {_ i j} e =>
    ((C.cup e).flip.comp (g j)).flip.comp (f i)

lemma cross_apply (f : A.Hom C) (g : B.Hom C) {i j k : ℕ}
    (e : i + j = k) (x : A i) (y : B j) :
    cross f g e x y = C.cup e (f i x) (g j y) := rfl

variable (A) {i j k : ℕ}

/-- Homogeneous powers. -/
def pow (x : A i) : (m : ℕ) → A (i * m)
  | 0 => A.one
  | m + 1 => A.cup (Nat.mul_succ _ _).symm (pow x m) x

@[simp] lemma pow_zero (x : A i) : A.pow x 0 = A.one := rfl

lemma pow_succ (x : A i) (m : ℕ) :
    A.pow x (m + 1) = A.cup (Nat.mul_succ _ _).symm (A.pow x m) x := rfl

@[simp]
lemma Hom.map_pow {A : GAlg K} (f : A.Hom B) (x : A i) (m : ℕ) :
    f _ (A.pow x m) = B.pow (f _ x) m := by
  induction m with
  | zero => exact f.map_one
  | succ _ ih => simp [pow_succ, ih]

def Connected : Prop := Function.Bijective (fun c : K => c • A.one)

def Point : Prop := A.Connected ∧ ∀ i, i ≠ 0 → Subsingleton (A i)

end GAlg
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
