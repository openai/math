module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Context
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI

/-!
# Spatial transfer of covariance to raw traces

Starting with slices in individual propagation charts (including
nearby tilts), we want matching of the raw covariance to the prescribed
profile, and this determines the long gauge component of the profile.

This includes, in particular, changing spatial coordinates for
high-frequency contributions. See Ri4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

local notation "N" => Freq.N

section
variable [Freq]

structure Profiles (d : Hy Core) (P : Hy Plan) (ℓ : Hy ℝ) (bkg : Side → Fields)
    (π : Side → Plate) : Prop where
  fields (i : Side) : (π i).toFields = bkg i
  good (i : Side) : (π i).Good P ℓ (Cyl.met d.g) (glow d) i
  common : Plate.Common P π

/-- Prepared covariance, and spectral tightness allowing us to
discard the out-of-band part of the data upon realization. -/
structure Matched (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (c : Hy Chart)
    (π : Plate) (A : Family (NoiseSlot → Tensor)) : Prop where
  cov : Rf.Match π.spec (fun s => crop P ℓ i c N (A s))
  tight (s : Family NoiseSlot) :
    OBall subpow 1 (crop P ℓ i c N (A s) - limited P ℓ i N (A s)) (N ^ 60)⁻¹

end

/-- Paired profiles, uniform for any launch programs satisfying
the local slice hypotheses on this background. -/
class API : Prop where
  plate [Freq] [Later] {d : Hy Core} {P : Hy Plan} {ℓ : Hy ℝ}
    {bkg : Side → Fields} {c : Hy Chart} :
    Context d → Mass.Day c d → Std 1 c.B → Staging d P ℓ bkg →
    ∃ π : Side → Plate, Profiles d P ℓ bkg π ∧
      ∀ (i : Side) {bs : Family (Backstage NoiseSlot)} {u : Hy Seed},
        Temporal.ReadsAll c d bs u →
        Matched P ℓ i c (π i) ((bs.toTroupe N c).wave u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
