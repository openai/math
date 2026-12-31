module

public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Law.Step
public import OAI.NumberTheory.Langlands.Calibration.Defs

/-!
# Bipartite chart test

Suppose one wants directions which correspond to small perturbations
whose real floor passes bipartite-chart tests. This module spells out
a minimal bipartite criterion (see `BP`). It will suffice for our
calibration direction space.

Precisely, restrict a chart probe test as in the manuscript to:
* an index quiver of two vertices and n parallel arrows;
* shifted endpoint tests;
* arrows between representables times coefficients, given by
  external arrow combinations; test also on all shifts of
  the cone of such an arrow.

We encode exactly the readings needed here, not retaining any
complex dg model. Recall that by the cone long exact sequence
the length on a shifted cone is

    len targetⱼ − rkⱼ + len sourceⱼ₊₁ − rkⱼ₊₁

with j the cohomological grade; and taking cohomology commutes
with tensoring here (biexact). Thus in this restriction we ask for:
graded indicators in a limit step, lengths as prescribed on
endpoints, and the displayed formula on the external cone tests.
For that formula, the lengths *input* are also the prescribed
readings, on the target/source with coefficients.

Can weaken further:
* Only endpoint lengths at degree 0.
* No bounded-complex or descent condition.
* Realizers can depend on grade, linked solely through
  the cone length calculations (we won't need that the step
  itself doesn't vary).
* Only diagrams in the source with identical (independently
  realizable) left and right vertex.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open CategoryTheory.Langlands

open Law _root_.CategoryTheory

variable [Serre.Available.{0}] {C : TriCat.{0}} {A : Ac.{0}}
variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A]

/-- Reading on cone tests of an arrow. -/
def OnCone (w : C → ℝ) {X Y : C} (f : X ⟶ Y) (r : ℤ → ℝ) : Prop :=
  ∀ ⦃Z⦄ ⦃g : Y ⟶ Z⦄, C.tri f g → ∀ j : ℤ,
    w (C.shift Z j) =
      w (C.shift Y j) - r j + (w (C.shift X (j+1)) - r (j+1))

/-- Test on two vertices with n arrows between. -/
def BP (S : ActionA C.ac A) (w : C → ℝ) : Prop :=
  ∀ (X : C.ac) (n : ℕ) (f : Fin n → Mor X X),
    ∃ (I : Type) (U : UFrame I)
      (rep : ℤ → Fmt (Step U A) (Fin n)),
      len _ (rep 0).src = w (C.unpack X) ∧
      len _ (rep 0).tgt = w (C.unpack X) ∧
      ∀ q : Fmt A (Fin n),
        OnCone w (Fmt.pair S ⟨X, X, f⟩ q).untri
          (fun j => (len _).rk (Fmt.pair (tensorBi _) (rep j) (q.map (U.rankedDiag A))))

/-- Real span of changes in real part which pass the test,
among local prices. -/
def bpDir (S : ActionA C.ac A) (P : Price C) : Submodule ℝ (C → ℝ) :=
  Submodule.span ℝ
    {x | ∃ Q : Price C,
      P.Disp Q (1/4) ∧ (∃ K, ∀ X, ‖Q.Z X‖ ≤ K * P.mass X) ∧
      BP S (Q.r (-1/2)) ∧
      x = fun X => (Q.Z X).re - (P.Z X).re}

end OAI.NumberTheory.Langlands.Calibration
