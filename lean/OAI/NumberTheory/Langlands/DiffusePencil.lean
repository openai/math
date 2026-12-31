module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Fintype.Basic

/-!
# Diffuse pencil parameter

Signature of Paper 2 fc:stack:pencil, second assertion; also
the related co-countable choice of a scalar.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Two independent copies differ by an automorphism. -/
def Mor.Diffuse {C : Ac} [SemTensor C] {X : C} (t : Mor X X) : Prop :=
  Mor.IsIso (t ▷ₐ X - X ◁ₐ t)

/-- No common kernel. -/
def JointMono {C : Ac} [Abel C] {X Y : C} {ι : Type*} (s : ι → Mor X Y) : Prop :=
  ∀ x : El X, (∀ i, s i x = 0) → x = 0

/-- Interface: injectivity of the pencil in any tensor rank category. -/
class HaveDiffuse : Prop where
  pencil_monic {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
    {L : C} {t : Mor L L} (ht : t.Diffuse)
    (E : ℕ → C) {d : ℕ} (s : (j : ℕ) → Fin d → Mor (E j) (E (j+1)))
    (hm : ∀ j, JointMono (s j))
    (hc : ∀ j i k, s j i ≫ₐ s (j+1) k = s j k ≫ₐ s (j+1) i) :
    Mor.Monic (∑ i : Fin d, s 0 i ⊗ₐ (t ^ (i : ℕ)))

  pencil_cocountable {C : Ac.{0}} [Abel C] [Measured C]
    {X : C} {d : ℕ} (s : Fin d → Mor X X)
    (hm : JointMono s) (hc : ∀ i j, Commute (s i) (s j))
    {K : Type} (t : K → Mor X X)
    (hd : ∀ a b, a ≠ b → (t a - t b).Monic)
    (ht : ∀ a b, Commute (t a) (t b))
    (hts : ∀ a i, Commute (t a) (s i)) :
    Set.Countable {a : K | ¬ IsUnit (∑ i : Fin d, t a ^ (i : ℕ) * s i)}

export HaveDiffuse (pencil_monic pencil_cocountable)

