module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cruise
import OAI.NumberTheory.BirchSwinnertonDyer.Shore


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cruise
open BSDSpec.Conductor _root_.Function Function

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {p q : Nat.Primes}
    (c : Cruise P p q) {n : ℕ}
    (χ : Character q n) (hn : ∃ a, n = p.val ^ a)

include c χ

lemma points (hr : (E.bc (algebraMap ℚ (K q n))).rank = E.rank) :
    Surjective (E.extend ℚ (K q n)) := by
  exact c.points_impl χ hr

include hn

lemma noP : NoP (E.pts (K q n)) p := by
  exact c.noP_impl χ hn

variable [Places (K q n)]

lemma minSel_iff_stable :
    E.MinSel p (K q n) ↔ E.Stable p (K q n) :=
  E.test_minSel _ _ (c.noP χ hn)

lemma minSel_iff_run [NeZero n] :
    E.MinSel p (K q n) ↔ χ.Run P := by
  exact c.run_impl χ hn

/-- Propagation of minimality. -/
lemma propagate [Places (K q p.val)] (h : E.MinSel p (K q p.val)) :
    E.MinSel p (K q n) := by
  exact c.propagate_impl χ hn h

lemma propagate_stable [Places (K q p.val)] (hd : p.val ∣ n) (h : E.Stable p (K q p.val)) :
    E.Stable p (K q n) :=
  (c.minSel_iff_stable χ hn).mp (c.propagate χ hn <|
    (c.minSel_iff_stable (χ.lower hd) ⟨1,(pow_one _).symm⟩).mpr h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cruise
