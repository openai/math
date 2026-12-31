module

public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.Panel.Law.CanonicalLaw
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.Combinatorics.Langlands.PairShear
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Pairs on a flag page

Covers compatibility with opposite cuts and the joint Gaussian law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Book

open Combinatorics.Langlands

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {Ω ι : Type} (B : Book Ω (Score2 L)) [Fintype ι] (p : Page Ω ι)

/-- Additive family along a page. -/
def flag (x : ι → ℝ) : Score L := (B (p.point x)).toScore

theorem flag_add (x y) : B.flag p (x + y) = B.flag p x + B.flag p y := by
  rw [flag, B.map_point_add, Score2.coneAdd_eq]
  rfl

theorem flag_smul {a : ℝ} (h : 0 ≤ a) (x) :
    B.flag p (a • x) = (B.flag p x).scale a := by
  rw [flag, B.map_point_smul _ _ h, Score2.dilate_eq]
  rfl

theorem isCompl (x) (s : ℝ) :
    IsCompl ((B.flag p x).ge s) ((B.flag p (-x)).gt (-s)) :=
  PairShear.isCompl (B.flag_add p) x s

theorem split_ge (x y) (s t : ℝ) :
    ((B.flag p y).ge t ⊓ (B.flag p x).ge s) ⊔ ((B.flag p y).ge t ⊓ (B.flag p (-x)).gt (-s))
      = (B.flag p y).ge t :=
  PairShear.split_ge (B.flag_add p) x y s t

theorem split_gt (x y) (s t : ℝ) :
    ((B.flag p y).gt t ⊓ (B.flag p x).ge s) ⊔ ((B.flag p y).gt t ⊓ (B.flag p (-x)).gt (-s))
      = (B.flag p y).gt t :=
  PairShear.split_gt (B.flag_add p) x y s t

theorem pairLaw_proj (x y) (a b : ℝ) :
    ((B.flag p x).pairLaw (B.flag p y)).map (fun z => a*z.1+b*z.2) =
      (B.flag p (a • x + b • y)).law :=
  PairShear.proj (B.flag_add p) (B.flag_smul p) x y a b

theorem Gaussian (hu : rk (⊤ : L) = 1)
    (hl : ∀ x, (B.flag p x).law = p.gauss B.rate x) (x y) :
    Panel.Law.Gaussian p B.rate x y ((B.flag p x).pairLaw (B.flag p y)) where
  prob := ⟨by rw [← ofReal_measureReal, Score.pairLaw_real_univ, hu, ENNReal.ofReal_one]⟩
  mom := by
    have h := B.pairing_point p x y
    rw [Score2.pairing_eq] at h
    exact h
  proj a b := by rw [B.pairLaw_proj, hl]

theorem canonical_pair (hu : rk (⊤ : L) = 1)
    (hl : ∀ x, (B.flag p x).law = p.gauss B.rate x) (x y) :
    (Panel.Law.canonical Ω B.rate).pair p x y = (B.flag p x).pairLaw (B.flag p y) :=
  Panel.Law.canonical_pair B.rate_nonneg (B.Gaussian p hu hl x y)

end OAI.NumberTheory.Langlands.Book
