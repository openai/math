module

public import OAI.NumberTheory.BSD.C02.Launch.Defs
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.G.Reset
public import OAI.NumberTheory.HeckeWeil.G.Testable
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Strong.Scalable

@[expose] public section
namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G

class LaunchAPI : Prop where
  make {P : Type} {ν : P → ℝ} (S : Stage ν) [Windowed S.toBare]
      (ht : S.Trimmed) (hr : Robust S) (hw : Witnessed S.tests S.h)
      (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ (A : AC) (_ : A.Tensor) (_ : A.Ambient) (_ : A.Dense) (_ : A.Scalable),
      Nonempty (Launch S Λ A)

end OAI.NumberTheory.BSD.C02
