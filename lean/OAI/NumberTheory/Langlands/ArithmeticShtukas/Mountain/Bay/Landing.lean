module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Pier

/-!
# Bare terminal parking of an appointment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open _root_.CategoryTheory LatticeModifications Supply Emission Filter
open scoped Ac
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records} {g : Face}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

variable [BareLaw] [HarborLaw] [Theme.GrowLaw]
  {b : U.Branch V} {k : Shift x b y}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {γ : TempoBand V} {B : T.Patch} {F : Face} {i : S.Pad U} {j : T.Pad V}

/-- Apply with a fires certificate: Air at board(k), wall deduced
from delivery, choir for dispatch. Works at any ratio. -/
lemma Bay.sendOff {π : (W.bind R).Reindex V} {r : ℝ}
    (air : k.Air p q s g i.data (k.board B i) r)
    (wall : y.Ground γ q s B g F)
    (hi : B.Fits γ g F (i.roll b (k.board B i)))
    (hj : B.Fits γ g F j) (le : i.tempo.roll b ≤ j.tempo)
    (e : y.Choir π q s g j.data) :
    Bay (g := g) x U i.data y π j.data ((bareDepot K .direct).sendOff k B π g F i j) := by
  have start := HarborLaw.air air
  have middle := Harbor.walk wall hi hj le
  have first := start.trans middle
  have last := HarborLaw.scan e
  have result := first.trans_bay last
  exact result

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
