module

public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C13.Change.Trail

/-!
# Internal milestone: horizontal matches raw

To use in vertical moves.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C13
open C07 RankCircuits.EC

/-- Horizontals known to match the raw ones. -/
def MatchesRaw (S : ArithSys) (E : Geo) {ι : Type} [Finite ι]
    (c : ℚ) (T : S.A.Bundle) (p : ι → Dyad → ℝ → T.DCut) : Prop :=
  ∃ e : Echo (horizObj S.coord (fun _ : ι => c)) T, ∀ i (g : Dyad) r,
    e.gen (horizPkt S.coord E (fun _ => c) i g r) (p i g r)

class Mirrors : Prop where
  raw {X : Case} {S : ArithSys} (F : BSD.Mixed.Bank X S) (dir : Fin X.a)
      {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ) {c : ℚ} (hc : 0 < c) :
    MatchesRaw S X.E c (F.turn dir z t c) (F.tab dir z t c)

end OAI.NumberTheory.BSD.C13
