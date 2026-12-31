module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Cable

/-!
# The stripped-price gauge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office

variable {o : Office d}

namespace Orchestra

variable (u : o.Orchestra)

abbrev rawCost (J) (s : ℕ) := (u.wires o.line J s).stripped (o.g.κ*(scale s * J))

def Boiling : Prop :=
  ∀ J, 0 < J → ∃ C : ℝ, ∀ᶠ s in haze.f,
    ∀ p ∈ o.E, ∀ i (f : o.Word s → ℝ),
      let m := mgf (o.g.κ*(scale s * J)) f
      (u.rawCost J s f p i).price ∈
        Set.Icc ((m - C * scale s : ℝ) : EReal) ((m + C * scale s : ℝ) : EReal)

end Orchestra

variable (d) [VerticalSystem] [HaveSun]

def Boiler : Prop :=
  ∀ o : Office d, o.Authorized → ∀ u : o.Orchestra, u.Plays → u.Boiling

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
