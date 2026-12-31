module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Two more section tests

* Sharp inclusion: if through durations specified by a profile `f`
  the high target `X` (at relevant translates) specializes inside
  the low target `Y`, sections of `X` pass the test with profile `f`
  and target `Y` exactly. No small thickness required.
* Sufficiency: small leakage of clear cuts along one strategy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

class SharpAPI : Prop where
  sharp {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) {w : ℝ} (hw : 0 ≤ w)
      {A : R.Bundle} {X Y : A.Cut} (hx : s.Core A X) (hy : s.Core A Y) {f : Profile G}
      (h : ∀ (γ : ReturnGerm P), γ.Selected s → ∀ (u : TimeGroup G),
        ∀ {b : ℝ}, 0 < b → b < scale (u * γ.theta s) * f u →
        γ.directed A (m * b) (fun _ => s.act A (u * γ.theta s) X)
          (fun n => s.act A (tauBack n) Y) = 0) :
    k.sections s w A X ≤ Y.boxPlus (k.ker w f)

  leak_approx {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) {w : ℝ} (hw : 0 ≤ w)
      {A : R.Bundle} {X : A.Cut} (hx : s.Core A X) {C : Sb (A.gen ⊗ₒ (k.T w).gen)}
      (h : ∀ ε > (0 : ℝ), ∃ᶠ f in Profile.thin G,
        ∃ C', (A.tensor (k.T w)).Clear C' ∧ gap C C' ≤ ε ∧
          gap C' (X.boxPlus (k.ker w f)) < f.mass * ε) :
    C ≤ k.sections s w A X

namespace KernelSource.Good

export SharpAPI (sharp leak_approx)

theorem leak [SharpAPI]
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} (hk : k.Good s m) {w : ℝ} (hw : 0 ≤ w)
    {A : R.Bundle} {X : A.Cut} (hx : s.Core A X) {C : Sb (A.gen ⊗ₒ (k.T w).gen)}
    (hc : (A.tensor (k.T w)).Clear C)
    (h : ∀ ε > (0 : ℝ), ∃ᶠ f in Profile.thin G,
      gap C (X.boxPlus (k.ker w f)) < f.mass * ε) :
    C ≤ k.sections s w A X :=
  hk.leak_approx hw hx fun ε hε =>
    (h ε hε).mono fun _ h => ⟨C, hc, by simpa using hε.le, h⟩

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections

