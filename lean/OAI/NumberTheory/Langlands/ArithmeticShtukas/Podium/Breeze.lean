module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Workspace

/-!
# Changes of layout as winds

Use literal storage identity whenever possible. `inflator` adds only
roles. `down` keeps roles, compresses using the square of the
lamp squeeze.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

variable {S : Store} (r : S.Routes)

lemma cache_seed : (cache r).regionSeed ≤ (big r).regionSeed :=
  r.mono (Lane.cacheSeed_hold.trans Lane.hold_seed)

/-- Breathe in: add R₂ to seed roles. -/
abbrev inflator : Wind (small r) (big r) :=
  Wind.byLe Layout.sub₁ le_rfl

/-- Compress for cache. -/
abbrev down : Wind (big r) (cache r) :=
  Wind.byMove (boost r) .rfl (boost_seed r).le

/-- Release cache. -/
abbrev up : Wind (cache r) (big r) :=
  Wind.byLe .rfl (cache_seed r)

/-- Add R₂ and compress, then land in ordinary storage. -/
abbrev breeze : Wind (small r) (big r) :=
  Wind.byMove (boost r) Layout.sub₁ ((boost_seed r).le.trans (cache_seed r))

lemma fee_movement : S.act (boost r * squeeze r) ⊤ = (cache r).regionSeed := by
  rw [S.mul_act, squeeze_top, boost_seed]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
