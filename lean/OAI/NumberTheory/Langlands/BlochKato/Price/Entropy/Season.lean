module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Reading
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Singular measures

Also an interface with main facts for moments. See
`SeasonProof` and other files for proofs and full MS
results.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- Finite measure of prescribed mass representing the tail. -/
def Singular (r : Rank C) {X Y : C} (f : Mor X Y) (μ : Measure unitInterval) : Prop :=
  IsFiniteMeasure μ ∧ μ.real univ = (r.dim X : ℝ) ∧ ∀ a : ℝ, 0 ≤ a →
    tail r f a = ∫ x : unitInterval, max ((x : ℝ) - a) 0 ∂μ

/-- The row singular measure. We will show that `Singular`
is satisfiable and uniquely determines its final argument. -/
def law (r : Rank C) {X Y : C} (f : Mor X Y) : Measure unitInterval :=
  Classical.epsilon (Singular r f)

structure Season (C : Ac.{0}) [Tensor C] : Prop where
  finite (r : Rank C) {X Y : C} (f : Mor X Y) : IsFiniteMeasure (law r f)
  mass (r : Rank C) {X Y : C} (f : Mor X Y) :
    (law r f).real univ = (r.dim X : ℝ)
  hinge (r : Rank C) {X Y : C} (f : Mor X Y) {a : ℝ} (ha : 0 ≤ a) :
    tail r f a = ∫ x : unitInterval, max ((x : ℝ) - a) 0 ∂(law r f)
  mean (r : Rank C) {X Y : C} (f : Mor X Y) :
    ∫ x : unitInterval, (x : ℝ) ∂(law r f) = (r.val f : ℝ)
  id (r : Rank C) (X : C) :
    law r (aid X) = ENNReal.ofReal (r.dim X) • Measure.dirac 1
  cont (r : Rank C) {X Y : C} (f : Mor X Y) : Continuous (tail r f)
  lift (r : Rank C) {X Y Z : C} (f : Mor X Y) (g : Mor X Z) {a : ℝ} (ha : 0 ≤ a) :
    tail r (bip.lift f g) a ≤ tail r f a + tail r g a
  desc (r : Rank C) {X Y Z : C} (f : Mor X Z) (g : Mor Y Z) {a : ℝ} (ha : 0 ≤ a) :
    tail r (bip.desc f g) a ≤ tail r f a + tail r g a
  lower (r : Rank C) {X Y Z W : C} (f : Mor X Y) (g : Mor Z W)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail r f a * tail r g b ≤ tail r (f ⊗ₐ g) (a * b)
  upper (r : Rank C) {X Y Z W : C} (f : Mor X Y) (g : Mor Z W)
    {a : ℝ} (ha : 0 ≤ a) :
    tail r (f ⊗ₐ g) a ≤ ∫ x : unitInterval, ∫ y : unitInterval,
      max ((x : ℝ) * (y : ℝ) - a) 0 ∂(law r g) ∂(law r f)
  witness (r : Rank C) {X Y : C} (f : Mor X Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ (D : Ac.{0}) (_inst : Tensor D) (s : Rank D) (F : TFun C D) (z : Scalars D),
      r.Keeps s F ∧ (s.val z : ℝ) = a ∧
      (s.val (bip.lift (tScalar z _) (F.map f)) : ℝ) = a * (r.dim X : ℝ) + tail r f a

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
