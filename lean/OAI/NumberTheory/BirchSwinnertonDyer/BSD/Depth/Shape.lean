module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

universe v u

namespace BSD.Depth

/-!
# Shapes and formats for depth matrices

A `Shape` is a countable list with integer depths, and moderate numbers
of coordinates up to each absolute depth. `Format` is the uniform version
for a family of shapes. A `DSeq` decorates the coordinates with objects.
-/

structure Shape where
  ι : Type
  d : ι → ℤ
  finite : ∀ n : ℕ, Finite {i // (d i).natAbs ≤ n}
  moderate : Moderate (fun n : ℕ => ell n)
    (fun n => (Nat.card {i // (d i).natAbs ≤ n} : ℝ))

attribute [instance] Shape.finite

/-- Depth sequence of objects. -/
structure DSeq (C : Type u) extends Shape where
  obj : ι → C

namespace Shape

abbrev Ball (S : Shape) (n : ℕ) := {i // (S.d i).natAbs ≤ n}

instance (S : Shape) : Countable S.ι := by
  let f : S.ι → (Σ n, S.Ball n) := fun i => ⟨_, i, le_refl _⟩
  have hinj : Function.Injective f := by
    intro i j e
    exact congrArg (fun p : Σ n, S.Ball n => p.2.val) e
  exact hinj.countable

def Nonneg (S : Shape) : Prop := ∀ i, 0 ≤ S.d i

end Shape

variable {A B : Type*}

/-- Uniform format with size parameter `u`. -/
def Format (u : A → ℝ) (S : A → Shape) : Prop :=
  Moderate (fun i : A × ℕ => |u i.1| + ell i.2)
    (fun i => Nat.card ((S i.1).Ball i.2))

namespace Format

variable {u v : A → ℝ} {S : A → Shape}

theorem moderate (h : Format u S) (n : A → ℕ) (hn : Moderate u (fun i => n i)) :
    Moderate u (fun i => Nat.card ((S i).Ball (n i))) :=
  (Moderate.comp h (fun i => (i,n i))).mono ((Poly.refl u).abs.add hn.ell)

theorem comp (h : Format u S) (r : B → A) :
    Format (fun i => u (r i)) (fun i => S (r i)) :=
  Moderate.comp h (fun i : B × ℕ => (r i.1, i.2))

theorem mono (h : Format u S) (hv : Poly v u) : Format v S := by
  apply Moderate.mono h
  apply Poly.add
  · apply ((hv.comp Prod.fst).abs).mono
    apply (Poly.refl _).of_le'
    exact fun _ => le_add_of_nonneg_right (ell_nonneg _)
  · apply (Poly.refl _).of_le'
    intro i
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem reindex (h : Format u S) (r : B → A)
    {w : B → ℝ} (hw : Poly w (fun i => u (r i))) :
    Format w (fun i => S (r i)) :=
  (h.comp r).mono hw

theorem const (u : A → ℝ) (S : Shape) : Format u (fun _ => S) := by
  apply (S.moderate.comp (fun i : A × ℕ => i.2)).mono
  apply (Poly.refl _).of_le'
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem of_finite [∀ i, Finite (S i).ι] (h : Moderate u (fun i => Nat.card (S i).ι)) :
    Format u S := by
  apply Moderate.of_le'
  · apply (h.comp (fun i : A × ℕ => i.1)).mono
    apply (Poly.refl _).of_le'
    exact fun _ => le_add_of_nonneg_right (ell_nonneg _)
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end Format

/-! ## Shape constructors

These and `DSeq` counterparts reduce transparently, so that e.g. object at
`Sum.inl i` reduces for tactic matching. Tradeoff: instance `Finite (S.Ball n)`
works with abstract `S`, may require `S.finite n` explicitly for reducible shapes.
-/

namespace Shape

abbrev ofFinite (I : Type) [Finite I] (d : I → ℤ) : Shape where
  ι := I
  d := d
  finite _ := inferInstance
  moderate := by
    apply (Moderate.const _ (Nat.card I)).of_le'
    intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective

abbrev empty : Shape := ofFinite Empty Empty.elim

abbrev single (d : ℤ) : Shape := ofFinite Unit (fun _ => d)

def restrBallEmb (S : Shape) (p : S.ι → Prop) (n : ℕ) :
    {i : Subtype p // (S.d i).natAbs ≤ n} ↪ S.Ball n where
  toFun i := ⟨i.1.1, i.2⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (congrArg (fun i : S.Ball n => i.val) h))

theorem restr_bound (S : Shape) (p : S.ι → Prop) (n : ℕ) :
    |(Nat.card {i : Subtype p // (S.d i).natAbs ≤ n} : ℝ)| ≤ Nat.card (S.Ball n) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact Nat.card_le_card_of_injective _ (restrBallEmb S p n).injective

abbrev restr (S : Shape) (p : S.ι → Prop) : Shape where
  ι := Subtype p
  d i := S.d i
  finite n := Finite.of_injective _ (restrBallEmb S p n).injective
  moderate := S.moderate.of_le' (restr_bound S p)

abbrev sumDepth (S T : Shape) : S.ι ⊕ T.ι → ℤ :=
  Sum.rec S.d T.d

def sumBallEquiv (S T : Shape) (n : ℕ) :
    {i // (sumDepth S T i).natAbs ≤ n} ≃ (S.Ball n ⊕ T.Ball n) where
  toFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr i,h⟩ => .inr ⟨i,h⟩
  invFun
    | .inl i => ⟨.inl i.1, i.2⟩
    | .inr i => ⟨.inr i.1, i.2⟩
  left_inv := by rintro ⟨i|i,h⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem card_sumBall (S T : Shape) (n : ℕ) :
    (Nat.card {i // (sumDepth S T i).natAbs ≤ n} : ℝ) =
      (Nat.card (S.Ball n) : ℝ) + Nat.card (T.Ball n) := by
  rw [Nat.card_congr (sumBallEquiv S T n), Nat.card_sum, Nat.cast_add]

abbrev sum (S T : Shape) : Shape where
  ι := S.ι ⊕ T.ι
  d := sumDepth S T
  finite n := Finite.of_injective _ (sumBallEquiv S T n).injective
  moderate := (S.moderate.add T.moderate).congr (fun n => (card_sumBall S T n).symm)

end Shape

namespace Format

variable {u : A → ℝ} {S T : A → Shape}

theorem single (u : A → ℝ) (d : A → ℤ) : Format u (fun i => Shape.single (d i)) :=
  of_finite (Moderate.const _ (Nat.card Unit))

theorem restr (h : Format u S) (p : ∀ i, (S i).ι → Prop) :
    Format u (fun i => (S i).restr (p i)) :=
  Moderate.of_le' h (fun j => Shape.restr_bound _ _ j.2)

theorem sum (h : Format u S) (k : Format u T) :
    Format u (fun i => (S i).sum (T i)) :=
  (Moderate.add h k).congr (fun j => (Shape.card_sumBall _ _ j.2).symm)

end Format

variable {C : Type u}

abbrev Shape.const (S : Shape) (X : C) : DSeq C := ⟨S, fun _ => X⟩

namespace DSeq

abbrev empty (C : Type u) : DSeq C := ⟨.empty, Empty.elim⟩

abbrev single (d : ℤ) (X : C) : DSeq C := (Shape.single d).const X

abbrev restr (X : DSeq C) (p : X.ι → Prop) : DSeq C :=
  ⟨X.toShape.restr p, fun i => X.obj i.1⟩

abbrev sum (X Y : DSeq C) : DSeq C :=
  ⟨X.toShape.sum Y.toShape, Sum.rec X.obj Y.obj⟩

abbrev map {D : Type*} (X : DSeq C) (f : C → D) : DSeq D :=
  ⟨X.toShape, fun i => f (X.obj i)⟩

end DSeq

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
