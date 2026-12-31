module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Venue

/-!
# Comparing launch at neighboring knobs

There is a canonical comparator simply by putting the mass symbol
to zero. Discontinuous choices in setting mass do not matter for
the small estimate against this comparator.

The comparator can be coupled using just the common modes.
It is enough to present the test slot by slot (unused slots on one
side may formally be set to zero on the other).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Troupe

namespace Venue

variable [Freq] [UIdx]

/-- Massless venue. -/
def dry (v : Venue) : Venue := { v with m := 0 }

/-- Mode coefficients of a particular slot. -/
def row (v : Venue) (s : Option NoiseSlot) (j : ℤ) : Arr Note :=
  v.palette.tag j (s.elim 0 unit)

variable [Wave.Data] [Duhamel]

/-- Wave at the slot for the massless comparator. -/
def soloDry (v : Venue) (δ : ℝ) (u : Seed) (s : Option NoiseSlot) : Tensor :=
  s.elim 0 ((v.dry.cast δ).wave u)

end Venue

local macro:max "atF[" f:term "]" x:term:max : term => `(letI : Freq := $f; $x)

local notation "N" => Freq.N

/-- Comparator estimates. -/
class SwitchTheory [Wave.Data] [Duhamel] : Prop where
  dry [Freq] [Later] {v : Family Venue} :
    Venue.Valid v → Ev (Loops v.P v.d) → Venue.Valid v.dry

  cost [Freq] [Later] {v : Family Venue} {δ : ℝ}
      {T : Hy Type} [∀ [UIdx], Nonempty T] {u : Family (T → Seed)} :
    Venue.Valid v → Venue.Valid v.dry → 0 < δ → δ < 1 → Batch δ u →
    ∀ s : Bool, MBill (mask s) (!s) True N
      (fun i => (v.cast δ).wave (u i) - (v.dry.cast δ).wave (u i))
      (noiseWeight N / N^2)

  couple {g : Freq} [Freq] [Later] {v : Family Venue} {w : Family (@Venue g)}
      {s : Family (Option NoiseSlot)} {t : Family (Option (atF[g] NoiseSlot))}
      {δ : ℝ} {u u' : Hy Seed} :
    Venue.Active v.dry δ u → (atF[g] (Venue.Active w.dry δ u')) →
    Tiny (N - g.N) → Tiny (v.c.B - (atF[g] w.c.B)) → Tiny (v.c.m - (atF[g] w.c.m)) →
    Ev (v.d = atF[g] w.d) → Ev (u = u') →
    Ev (∀ j k, k ∈ Wave.box v.c N → k ∈ atF[g] (Wave.box w.c N) →
      v.row s j k = atF[g] (w.row t j k)) →
    v.soloDry δ u s ≋ atF[g] (w.soloDry δ u' t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
