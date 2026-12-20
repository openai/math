module

public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import Mathlib.Algebra.Field.Rat

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.Transcendence.Tensor

variable {S I A D : Type}

/-- Layout: A-valued control label replicated over I (leg i at f i), then
payload of dimension D at one site s. -/
abbrev cvLay (f : I → S) (s : S) (A D : Type) :=
  (Layout.shared f A).prod (Layout.atom s D)

/-- Controlled vector tensor. -/
def cv (I : Type) [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) : ℚ :=
  shared I A ℚ p.1 * v (p.1 Classical.ofNonempty) p.2

theorem cv_eq [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) (i : I) :
    cv I v p = shared I A ℚ p.1 * v (p.1 i) p.2 := by
  unfold cv shared
  split
  · rename_i h
    rw [h Classical.ofNonempty i]
  · simp

end OAI.NumberTheory.EllipticRank.Star
