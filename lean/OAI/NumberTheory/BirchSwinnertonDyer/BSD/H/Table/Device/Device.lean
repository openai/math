module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeviceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Device

/-!
# Matrix observation against a test: shrinkage
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table.Device
open Flat
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F] {Λ A : Type} [Finite Λ]
variable {K : Type} [Field K] (d : Device F A)
    {t : Temp} {p : TF Point K} {ι : F →+* K} (h : Reader t p ι)
    {side : Base} (hs : 0 < ‖side‖)
    (C : Factor Point K Λ) (f : Λ → A) (x : Point)

include h hs

lemma price_atTest (s : ℝ≥0) {m : d.Row → ℝ} {a b : ℝ}
    (lo : ∀ i, a ≤ m i) (hi : ∀ i, m i ≤ b) :
    let P := (C * Factor.record x f).price p
    let Q := (C * Factor.mapCoeff ι (d.atTest side f x s m)).price p
    P + a ≤ Q ∧ Q ≤ P + b := by
  exact d.price_atTest_impl h hs C f x s lo hi

lemma price_atTest_anti (m : d.Row → ℝ) :
    Antitone (fun s : ℝ≥0 => (C * Factor.mapCoeff ι (d.atTest side f x s m)).price p) := by
  exact d.price_atTest_anti_impl h hs C f x m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table.Device
