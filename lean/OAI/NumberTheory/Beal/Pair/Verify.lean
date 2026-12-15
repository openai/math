module
public import OAI.NumberTheory.Beal.Pair.Ranges

/-!
# Sieve computation

Discharge each finite-verification goal from `Ranges.lean` by
`decide +kernel`. Each use automatically makes an auxiliary lemma;
this way each batch is checked in a separate declaration.
-/

public section
namespace OAI.NumberTheory.Beal.Pair.Ranges

-- Substantial computation; run synchronously to bound peak memory.
set_option Elab.async false
set_option maxHeartbeats 0

theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

end OAI.NumberTheory.Beal.Pair.Ranges
