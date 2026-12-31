module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Cooked UV latch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide Filter
open scoped Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
variable [Serre.Available.{0}]

namespace Radian

def portion (r : Radian x) (U : UFrame I) (m : T.Records) : Portion U (x.lamp m) :=
  (r.plate m).salad U

variable {F : Face}

/-- Paid sticker service from the yaw latch, including flavored packets,
monotone tape sends and the exact formula on meal garnishes. -/
structure Cooked (U : UFrame I) (m : T.Records) (σ : Bay F)
    (r : Radian x) (vol : Qty → ℝ) : Prop where
  flavor {w} : σ.Wide w →
    Flavor (m.station U F) (r.portion U m) w (1 - r.cents / vol w)
  sends {w w' A A'} : σ.Wide w → σ.Wide w' → w ≤ w' →
    Swarm (m.station U F) w A → Swarm (m.station U F) w' A' →
    ∀ f : Tape (x.machine m) A A',
      (mealMap U (x.lamp m) f).push (r.portion U m w A) ≤ r.portion U m w' A'
  garnished {t : Stereo.Sticker I} :
    t.Lit (m.station U F) → σ.Wide t.fare →
    ∀ E, HasRoom U (x.lamp m) (.word t.bag E) →
      morsel U (x.lamp m)
        (garnish (x.lamp m) t.bag (fun i => (r.plate m).cut i (t.bag i)) E) =
        r.portion U m t.fare (.word t.bag E)


end Radian
end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
