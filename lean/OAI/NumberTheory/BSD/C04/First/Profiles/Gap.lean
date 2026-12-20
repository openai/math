module
public import OAI.NumberTheory.BSD.Good
public import OAI.NumberTheory.BSD.C04.First.Criterion
public import OAI.NumberTheory.BSD.C04.E.Probes
public import OAI.NumberTheory.BSD.C04.D.Diagram
public import OAI.NumberTheory.BSD.C04.Ambient.Model

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04
open C02 RankCircuits.EC

/-- From specified test flags on the original tape to a full first diagram.
The new cost constant and vanishing error threshold are independent of the
triple `b`, the exhaustion, the hub family and the chosen first limit model.
The hypothesis `_hc` only asks for specification of suitable recipe limits;
the closure rules used here are in the type `SpecSet`. -/
class FirstGap : Prop where
  run (E : Geo) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : AgeError.Input,
    ∀ (b : GRW) {I : Type} {U : Ultrafilter I} [UFree U]
      {K : I → NF} {n : I → ℕ} (_hh : High U K n)
      (H : ∀ i, Hub C₀ (b.scale (K i)) (K i))
      (M : FirstModel U (fun i => (H i).firstTape) (fun _ => b.W * (b.R : ℝ)^b.g))
      (S : SpecSet M.a.L)
      (_hc : FirstCriterion (γ := ProbeGen E b) M.r₁ n
        (fun i => ((H i).probes E).eval) S.flag),
      Nonempty (FirstDiagram E (goodPrimes E) C T b M.a S)

end OAI.NumberTheory.BSD.C04
