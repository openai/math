module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineCuts
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

/-- Each nonfinal vertex used as an upper endpoint is a call optimizer
at some differentiable strike. -/
def Degree.Supervised (D : Degree L) (g : Grading L) : Prop :=
  ∀ i, g.hi i ≠ ⊤ → ∃ t, DifferentiableAt ℝ D.call t ∧ D.Opt t (g.hi i)

lemma Degree.Supervised.trim {D : Degree L} {g : Grading L}
    (h : D.Supervised g) : D.Supervised g.trim :=
  fun i => h i.1

namespace Paints

/-- A family of bonus swatches per pair of probes in a common block. -/
abbrev Paint.Extra (P : Paint) (J : Type) :=
  ∀ i, (P.axis i → ℝ) → (P.axis i → ℝ) → J → P.Swatch

namespace MatrixDegree

variable {P : Paint} (D : MatrixDegree P L)

/-- Finite energy at some PD test. Used on graded systems. -/
def Usable : Prop :=
  ∃ X : P.Swatch, P.PD X ∧ (D.view X).Finite


variable {J : Type} [Fintype J]

def extraBonus (extra : P.Extra J) (g : Grading L) (i : P.I) (x y : P.axis i → ℝ) : ℝ :=
  P.k i * ∑ j, D.squareMean g (extra i x y j)

def stairBonus (extra : P.Extra J) (g : Grading L) (i : P.I) (x y : P.axis i → ℝ) : ℝ :=
  P.k i * D.squareMean g (P.mix i x y) + D.extraBonus extra g i x y

/-- Energy-increment test at supervised gradings, with charges along a chain
(separate from the grading vertices). -/
def Stairs (e : P.Swatch → P.Swatch → ℝ) (extra : P.Extra J) : Prop :=
  ∀ (i : P.I) (x y : P.axis i → ℝ) (X : P.Swatch), P.PD X → P.probe i x ≤ X →
  ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (U : ι → L) (a : ι → ℝ),
    Monotone U → (∀ t, D.reg (U t)) → (∀ t, 0 < a t) →
  ∀ (g : Grading L), g.Positive → D.GradingRegular g →
    ((D.view X).fee U a).Supervised g →
    ((D.view X).fee U a).energy + e X (P.probe i y) +
      (∑ t, a t * (P.probe i y ⬝ₘ D.d (U t))) +
      D.stairBonus extra g i x y ≤ ((D.view (X + P.probe i y)).fee U a).energy

/-- Input condition of the chain criterion without any extra bonus. -/
abbrev BasicStairs (e : P.Swatch → P.Swatch → ℝ) : Prop :=
  D.Stairs e (0 : P.Extra Empty)

/-- Proposed Euler bound `e'` covered by `e` plus the extra bonus on `g`. -/
structure Covered (e : P.Swatch → P.Swatch → ℝ) (extra : P.Extra J) (g : Grading L)
    (e' : P.Swatch → P.Swatch → ℝ) : Prop where
  same (i : P.I) (x y : P.axis i → ℝ) :
    e' (P.probe i x) (P.probe i y) ≤ e (P.probe i x) (P.probe i y) + D.extraBonus extra g i x y
  other {i i' : P.I} (ne : i ≠ i') (x : P.axis i → ℝ) (y : P.axis i' → ℝ) :
    e' (P.probe i x) (P.probe i' y) ≤ e (P.probe i x) (P.probe i' y)

variable (extra : P.Extra J) (g : Grading L)

section
variable (i : P.I) (x y : P.axis i → ℝ)

lemma extraBonus_nonneg : 0 ≤ D.extraBonus extra g i x y :=
  mul_nonneg (P.k_pos i).le (Finset.sum_nonneg fun _ _ => D.squareMean_nonneg ..)

lemma stairBonus_nonneg : 0 ≤ D.stairBonus extra g i x y :=
  add_nonneg (mul_nonneg (P.k_pos i).le (D.squareMean_nonneg ..)) (D.extraBonus_nonneg ..)

@[simp] lemma extraBonus_zero : D.extraBonus (0 : P.Extra J) g i x y = 0 := by
  simp [extraBonus]

lemma stairBonus_zero :
    D.stairBonus (0 : P.Extra J) g i x y = P.k i * D.squareMean g (P.mix i x y) := by
  simp [stairBonus]

lemma stairBonus_trim : D.stairBonus extra g.trim i x y = D.stairBonus extra g i x y := by
  simp only [stairBonus, extraBonus, squareMean_trim]

lemma extraBonus_le {g h : Grading L} (r : g.Refinement h) :
    D.extraBonus extra g i x y ≤ D.extraBonus extra h i x y :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => D.squareMean_le r _) (P.k_pos i).le

end

lemma covered_self (e : P.Swatch → P.Swatch → ℝ) :
    D.Covered e extra g e where
  same _ _ _ := le_add_of_nonneg_right (D.extraBonus_nonneg ..)
  other _ _ _ := le_rfl

lemma Covered.refine {D : MatrixDegree P L} {extra : P.Extra J} {g h : Grading L}
    {e e' : P.Swatch → P.Swatch → ℝ} (hc : D.Covered e extra g e') (r : g.Refinement h) :
    D.Covered e extra h e' where
  same i x y := (hc.same i x y).trans (by gcongr; exact D.extraBonus_le extra i x y r)
  other := hc.other

end MatrixDegree
end Paints
end OAI.NumberTheory.BSD
