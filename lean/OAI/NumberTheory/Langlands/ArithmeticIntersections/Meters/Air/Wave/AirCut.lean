module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirBend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Under heat the cut test is identical
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements

namespace Wave
variable {r : Range}
variable (w : Wave r)

lemma full_depth : IsDepth (fun q : Plane => w.full q.re) :=
  ((w.full_lip.choose_spec.continuous.comp Complex.continuous_re).max
    continuous_const).lowerSemicontinuous

lemma cut_depth : IsDepth (fun q : Plane => w.cut q.re) :=
  ((w.cut_lip.choose_spec.continuous.comp Complex.continuous_re).max
    continuous_const).lowerSemicontinuous

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Nontrivial N] [Finite D]
variable (c : LocalScene p N) (a : Apt N) {y : Measurements.Reading p D}
variable [VerticalSystem] [TestAPI]

lemma cut_test (ok : y.Valid) (t) :
    putHeat c a D t r.base ⊔ c.test a t y (fun q => w.cut q.re) =
      putHeat c a D t r.base ⊔ c.test a t y (fun q => w.full q.re) := by
  have e := putRead_zero c a ok (rise 0) r.lo r.hi t r.base
  rw [putRead] at e
  calc
    _ = _ := congrArg (· ⊔ _) e.symm
    _ = _ := by
      rw [sup_assoc, ← c.test_max _ _ ok (isDepth_peak _ _ _ _ _) w.cut_depth]
      congr 2
      funext q
      simpa only [Pi.sup_apply,peak,zero_mul,add_zero] using w.recover q.re

end Wave
end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
