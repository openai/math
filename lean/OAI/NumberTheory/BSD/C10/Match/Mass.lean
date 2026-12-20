module

public import OAI.NumberTheory.BSD.C10.Pair.Core
public import OAI.NumberTheory.BSD.C10.Stage.Rank

/-!
# The seed mass function

Averaged gap in template rank.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.PairSeed

variable {e : Engine} (s : PairSeed e)
    {I : Idx} {E : e.External} (t : Formula e (s.base.cfg.pow I) E)

def mass (Z : QHerm I) : ℝ :=
  (s.root.pow I).rho Z (s.top t) - (s.root.pow I).rho Z (s.bot t)

theorem mass_eq_mean (Z : QHerm I) :
    s.mass t Z = (s.noise.sample.pow I).mean (s.massAt t Z) :=
  (Sample.mean_sub ..).symm

theorem mass_nonneg (Z : QHerm I) : 0 ≤ s.mass t Z :=
  sub_nonneg.mpr ((s.root.pow I).rho_mono Z (s.bot_le_top t))

end OAI.NumberTheory.BSD.C10.PairSeed
