module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank.Flank -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Playback -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix

/-!
# Exclusion of duals [V M]

From pins (targeting) to Pin (return estimate), i.e. Spectral Lemma for the
stabilization argument for A–C. Here is where the two long sides meet:

* `Playback` (also `Pencil`, `Tape`): if not Pin, construct a hypothetical dual
  (`Shade`, valid given targeting).
* `Flank`: no such dual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.World

set_option autoImplicit false

public section

open Focus Aug

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} [c.Ready]

theorem pin (h : World v K p) : Pin K p := /-impl-/ by
  by_contra hn
  obtain ⟨w, ℓ, seed⟩ := h.seed hn
  obtain ⟨d, hd⟩ := seed.playback.shade seed
  exact Flank.exclude hd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.World
