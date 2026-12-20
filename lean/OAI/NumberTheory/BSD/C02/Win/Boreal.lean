module
public import OAI.NumberTheory.BSD.C02.Win.Defs
public import OAI.NumberTheory.BSD.C02.Boreal.Stable

/-!
# Stability of windows through Gaussian construction
-/

public section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G

class WindowBoreal : Prop where
  stable {P : Type} {ν : P → ℝ} :
    BorealStable (fun S : Stage ν => Windowed S.toBare)

end OAI.NumberTheory.BSD.C02
