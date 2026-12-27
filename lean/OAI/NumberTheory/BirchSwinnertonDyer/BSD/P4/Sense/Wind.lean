module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Path

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Core

/-!
# Unary action on modified sensors

Wind transports a unary scalar-wire Sat through refinement and
coefficient modification to a Sat on the unary sensor word, respecting the
window actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open SharedCat P2 P3

namespace Sense

variable {R : Realization} {p : Nat.Primes} (S : Sense R p Unit)
variable [R.World] (w : Wrd Unit) {d e : Pole}

/-- Action on a unary word. -/
@[no_expose] noncomputable def wind (f : R.OSat S.dir d) :
    Sat (S.X w) (S.X w) (STw.path p d) := by
  exact S.breezeOp w f

lemma wind_sky (f : R.OSat S.dir d) :
    (S.sky w).Respects (S.sky w) (S.wind w f) := by
  exact S.breezeOp_sky w f

lemma wind_id :
    S.wind w (Sat.id _) = (Sat.id _).relax (map_zero (STw.path p)).ge := by
  exact S.breezeOp_id w

lemma wind_add (f g : R.OSat S.dir d) :
    S.wind w (f+g) = S.wind w f + S.wind w g := by
  exact S.breezeOp_add w f g

lemma wind_relax (f : R.OSat S.dir d) (h : d ≤ e) :
    S.wind w (f.relax h) = (S.wind w f).relax ((STw.path p).monotone' h) := by
  exact S.breezeOp_relax w f h

lemma wind_comp (f : R.OSat S.dir d) (g : R.OSat S.dir e) :
    S.wind w (f.comp g) =
      ((S.wind w f).comp (S.wind w g)).relax (map_add (STw.path p) d e).ge := by
  exact S.breezeOp_comp w f g

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
