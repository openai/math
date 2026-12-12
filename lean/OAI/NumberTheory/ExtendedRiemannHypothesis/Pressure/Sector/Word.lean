module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finsupp.Interval

/-!
# Words for graded sectors

We encode the finitely many infinite legs by two Finsupps (row and tap powers).
Words are copy-wise degree indices at fixed total; thus finite despite the
infinite legs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/-- Degree tuple. The split into two blocks is convenient in applications (row and tap
powers). -/
abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)

/-- Degree words in `n` copies with total `d`. -/
structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d

namespace Word

variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}

instance : CoeFun (Word n d) (fun _ => Fin n → D) := ⟨Word.val⟩

@[ext]
theorem ext {a b : Word n d} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

attribute [simp] sum_eq

theorem le [PartialOrder D] [CanonicallyOrderedAdd D] (a : Word n d) (i : Fin n) :
    a i ≤ d :=
  (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ a j)) (Finset.mem_univ i)).trans_eq a.sum_eq

private theorem finite [PartialOrder D] [CanonicallyOrderedAdd D] [LocallyFiniteOrderBot D] :
    Finite (Word n d) :=
  .of_injective (fun a i => (⟨a i, a.le i⟩ : Set.Iic d)) <|
    fun _ _ h => ext (fun i => congrArg Subtype.val (congrFun h i))

instance {d : ℕ} : Finite (Word n d) := finite

instance {X I : Type*} {d : Deg X I} : Finite (Word n d) := by
  classical
  exact finite

/-- Word on a product tuple resolved into its two blocks. -/
def prodEquiv {D' : Type*} [AddCommMonoid D'] (n : ℕ) (d : D × D') :
    Word n d ≃ (Word n d.1 × Word n d.2) where
  toFun a :=
    (⟨fun i => (a i).1, by rw [← Prod.fst_sum, sum_eq]⟩,
     ⟨fun i => (a i).2, by rw [← Prod.snd_sum, sum_eq]⟩)
  invFun p :=
    ⟨fun i => (p.1 i, p.2 i), Prod.ext
      (by rw [Prod.fst_sum]; exact sum_eq _)
      (by rw [Prod.snd_sum]; exact sum_eq _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Word on a Finsupp resolved into one word per axis. -/
def axesEquiv {I : Type*} [Finite I] (n : ℕ) (d : I →₀ D) :
    Word n d ≃ ((j : I) → Word n (d j)) where
  toFun a j := ⟨fun i => a i j, by rw [← Finsupp.finsetSum_apply, sum_eq]⟩
  invFun p :=
    ⟨fun i => Finsupp.equivFunOnFinite.symm (fun j => p j i), Finsupp.ext fun j =>
      by simp [Finsupp.finsetSum_apply]⟩
  left_inv a := ext fun i => by simp
  right_inv p := by ext; simp

end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
