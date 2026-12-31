module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Earn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Sb.BoxPlus

/-!
# Successive conditions

Paper 1 `transfer:successive`. In physical (not divided by tape
multiplier) units, and generalized to a varying payment, target, cost
and envelope. Single layer lemma and deduction of finite list version.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R}

/-- Cost allowance and shortness hypothesis, `transfer:short`. -/
structure Allows (s : Sample P G) (m : ℝ) (F : Profile G) (U : Profile.Cell G)
    (t : ℝ) (A : R.Bundle) (X Y : ℝ → A.Cut) (D : ℝ → ℝ) : Prop where
  nonneg (n) : 0 ≤ D n
  bounded : ∃ c, ∀ n, D n ≤ c
  short : ∃ η > 1,
    ∀ (γ : ReturnGerm P), γ.Selected s → ∀ u ∈ U,
      ∀ {α : ℝ}, 0 < α → α ≤ F (u * γ.theta s) →
      ∀ {b}, scale (u * γ.theta s) * (α + t) ≤ b →
        b ≤ η * (scale (u * γ.theta s) * (α + t)) →
      γ.directed A (m * b) X Y ≤ (m * b) * γ.lim fun i => D i.1

/-- The asymptotically cheap layer condition. -/
def lowTest (k : KernelSource R G) (w : ℝ) (A : R.Bundle)
    (Y : ℝ → A.Cut) (g : Profile G) (n : ℝ) :
    (A.tensor (k.T w)).Cut := (Y n).boxPlus (k.ker w (g.right (tauBack n)))

end KernelSource

open KernelSource

class SuccessiveAPI : Prop where
  gain_layer {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m)
      {w : ℝ} (hw : 0 ≤ w) {F : Profile G} {M : ℝ}
      (hf : LowerSemicontinuous F.toFun) (hM : ∀ z, F z ≤ M)
      {U : Profile.Cell G} {t : ℝ} (ht : 0 ≤ t)
      {A : R.Bundle} (hA : A.Neutral)
      {X Y : ℝ → A.Cut} (hy : A.Cheap Y)
      {D : ℝ → ℝ} (hd : Allows s m F U t A X Y D) :
      (A.tensor (k.T w)).Gain F.moment (fun n => (X n).boxPlus (k.ker w F))
        (k.lowTest w A Y (U.layer t))
        (fun n => k.mult * F.moment * ((kappa G).real U * (t + M)) * D n)

namespace KernelSource.Good

export SuccessiveAPI (gain_layer)

variable [SuccessiveAPI]
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
variable {k : KernelSource R G} {w : ℝ} {A : R.Bundle}

/-- `transfer:successive`.
For the manuscript specialization, take `Z X D` constant in n,
`Y` the low shift of fixed core targets (cheap by definition),
and divide the inequality by the multiplier.
-/
lemma successive (hk : k.Good s m) (hw : 0 ≤ w) {F : Profile G} {M : ℝ}
    (hf : LowerSemicontinuous F.toFun) (hM : ∀ z, F z ≤ M)
    (hA : A.Neutral)
    {ι : Type*} [Fintype ι] (U : ι → Profile.Cell G) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    {X Y : ι → ℝ → A.Cut} (hy : ∀ i, A.Cheap (Y i))
    {D : ι → ℝ → ℝ} (hd : ∀ i, Allows s m F (U i) (t i) A (X i) (Y i) (D i))
    {Z : ℝ → (A.tensor (k.T w)).Cut} (hz : ∀ n, (A.tensor (k.T w)).Rational (Z n))
    (hx : ∀ i n, Z n ≤ (X i n).boxPlus (k.ker w F)) :
    let B := A.tensor (k.T w)
    let S i := k.lowTest w A (Y i) ((U i).layer (t i))
    let J b := (B.d b).toReal + F.moment * rk b
    let cost i n := k.mult * F.moment * ((kappa G).real (U i) * (t i + M)) * D i n
    ∃ W : ℝ → B.Cut, ∃ e : ℝ → ℝ, (∀ n, B.Rational (W n)) ∧
      Tendsto (fun n => dist (Z n ⊓ Finset.univ.inf fun i => S i n) (W n)) atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ n, J (Z n) - (∑ i, cost i n) - e n ≤ J (W n) := by
  intro B S J cost
  have gain : ∀ i ∈ Finset.univ, B.Gain F.moment Z (S i) (cost i) :=
    fun i _ => (hk.gain_layer hw hf hM (ht i) hA (hy i) (hd i)).restrict (hx i)
  exact (Arith.Bundle.Gain.finite gain le_rfl (.exact_of hz)).represent

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
