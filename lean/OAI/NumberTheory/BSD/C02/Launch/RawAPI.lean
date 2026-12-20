module

public import OAI.NumberTheory.BSD.C02.Launch.RawLaunch
public import OAI.NumberTheory.BSD.C03.Realize.Laws
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.G.Reset

@[expose] public section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil G

class RawLaunchAPI : Prop where
  make {P : Type} {ν : P → ℝ} (S : Stage ν) [Windowed S.toBare]
      (ht : S.Trimmed) (hr : Robust S) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ (R : Shaped ν S.F) (_ : R.raw.Laws), Nonempty (RawLaunch S Λ R)

end OAI.NumberTheory.BSD.C02
